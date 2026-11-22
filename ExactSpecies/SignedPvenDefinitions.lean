module

public import Topologies.Domains.SignedIntegerDomains
public import Topologies.SignedModularSignatures
public import ExactSpecies.PvenDefinitions

set_option autoImplicit false

namespace ExactFlickerTheorem.ExactSpecies.SignedPvenDefinitions

@[expose] public section

open Topologies.Domains.SignedIntegerDomains
open Topologies.SignedModularSignatures

-- ============================================================================
-- SECTION 1: 6-WAY SIGNED P-VEN STRIKE CLASSIFICATION & BILATERAL V_d CHANNELS
-- ============================================================================

/-- Six-way disjoint classification of any signed coordinate `x : ℤ` relative to a
    prime P-ven channel `d` (`GUARD-24`: `d` denotes the P-ven divisor, never `p₁, p₂`). -/
inductive SignedPvenStrikeClass : Type
  | bangZeroAbsorber  : SignedPvenStrikeClass  -- x = 0 (!0 universal zero anchor)
  | unitHyperplane    : SignedPvenStrikeClass  -- x = +1 or x = -1
  | offRayNonMultiple : SignedPvenStrikeClass  -- d ∤ x (remainder ≠ 0)
  | signedPrimeSeed   : SignedPvenStrikeClass  -- x = +d or x = -d (|Z_ℤ| = 1)
  | preOnsetRedundant : SignedPvenStrikeClass  -- x = d * Z_ℤ with 2 ≤ |Z_ℤ| < d (owned by r < d)
  | candidateTailHit  : SignedPvenStrikeClass  -- x = d * Z_ℤ with |Z_ℤ| ≥ d (passes square-onset gate)
  deriving DecidableEq, Repr

/-- Quotient-retaining classifier on `ℤ` (`GUARD-44` compliant: inspects both `remainder`
    and `quotient.natAbs` of `signedQRSignatureOf x d`, guarded for `d < 2` at `!0`). -/
def classifySignedPvenStrikeExec (d : ℕ) (x : ℤ) : SignedPvenStrikeClass :=
  if x = 0 then
    .bangZeroAbsorber
  else if x.natAbs = 1 then
    .unitHyperplane
  else if d < 2 then
    .offRayNonMultiple
  else
    let sig := signedQRSignatureOf x d
    if sig.remainder ≠ 0 then
      .offRayNonMultiple
    else if sig.quotient.natAbs = 1 then
      .signedPrimeSeed
    else if sig.quotient.natAbs < d then
      .preOnsetRedundant
    else
      .candidateTailHit

/-- Single-carrier signed first-owner predicate bound to `x.natAbs` (`Rule 1`):
    `x` belongs to the signed composite `d`-ven `V_d^{comp, ±}` iff `|x| > d` and `Nat.minFac |x| = d`. -/
def inSignedPvenComp (d : ℕ) (x : ℤ) : Prop :=
  d < x.natAbs ∧ x.natAbs.minFac = d

/-- Positive vs. `!0`-reflected halves of the signed `d`-ven composite channel. -/
def inPosPvenComp (d : ℕ) (x : ℤ) : Prop := 0 < x ∧ inSignedPvenComp d x
def inNegPvenComp (d : ℕ) (x : ℤ) : Prop := x < 0 ∧ inSignedPvenComp d x

/-- `!0` Origin Reflection Bijection (`V_d^{comp, +} ↔ V_d^{comp, -}`):
    Negating `x` preserves the `natAbs` first-owner `d` while flipping the ray orientation. -/
theorem inSignedPvenComp_neg_iff (d : ℕ) (x : ℤ) :
    inSignedPvenComp d (-x) ↔ inSignedPvenComp d x := by
  unfold inSignedPvenComp
  rw [Int.natAbs_neg]

theorem inPosPvenComp_iff_neg_inNegPvenComp (d : ℕ) (x : ℤ) :
    inPosPvenComp d x ↔ inNegPvenComp d (-x) := by
  unfold inPosPvenComp inNegPvenComp
  rw [inSignedPvenComp_neg_iff]
  constructor
  · intro h; exact ⟨neg_lt_zero.mpr h.1, h.2⟩
  · intro h; exact ⟨neg_lt_zero.mp h.1, h.2⟩

/-- Disjointness of Distinct Signed P-ven Composite Channels (`d₁ ≠ d₂ → V_{d₁} ∩ V_{d₂} = ∅`). -/
theorem signedPvenComp_disjoint {d1 d2 : ℕ} (hne : d1 ≠ d2) (x : ℤ) :
    inSignedPvenComp d1 x → inSignedPvenComp d2 x → False := by
  intro h1 h2
  exact hne (h1.2.symm.trans h2.2)

/-- `!0` Exclusion Law: `0` never enters any `inSignedPvenComp d`. -/
theorem zero_not_inSignedPvenComp (d : ℕ) : ¬ inSignedPvenComp d 0 := by
  unfold inSignedPvenComp
  intro h
  have h0 : (0 : ℤ).natAbs = 0 := rfl
  have hlt := h.1
  rw [h0] at hlt
  exact Nat.not_lt_zero d hlt

/-- **Signed Square-Onset Cofactor Gate (`|x| ≥ d^2` on `ℤ` without false rejection of `-d^2`):**
    Every member of `inSignedPvenComp d x` satisfies `d * d ≤ x.natAbs`. -/
theorem sq_le_natAbs_of_inSignedPvenComp {d : ℕ} {x : ℤ} (hx : inSignedPvenComp d x) :
    d * d ≤ x.natAbs := by
  obtain ⟨h_gt, h_min⟩ := hx
  have h_pos : 0 < x.natAbs := lt_of_le_of_lt (Nat.zero_le d) h_gt
  have h_ne_one : x.natAbs ≠ 1 := by
    intro h1
    rw [h1] at h_min
    have hd1 : d = 1 := h_min.symm.trans Nat.minFac_one
    rw [hd1, h1] at h_gt
    exact lt_irrefl 1 h_gt
  have hd_prime : Nat.Prime d := h_min ▸ Nat.minFac_prime h_ne_one
  have hd_dvd : d ∣ x.natAbs := h_min ▸ Nat.minFac_dvd x.natAbs
  set u := x.natAbs / d
  have hmul : d * u = x.natAbs := Nat.mul_div_cancel' hd_dvd
  have hu_ge2 : 2 ≤ u := by
    by_contra hlt
    have hu_le1 : u ≤ 1 := Nat.le_of_not_lt hlt
    rcases Nat.eq_zero_or_pos u with hu0 | hu1
    · rw [hu0, mul_zero] at hmul; linarith
    · have hueq : u = 1 := le_antisymm hu_le1 hu1
      rw [hueq, mul_one] at hmul; linarith
  have hu_ne1 : u ≠ 1 := by linarith
  have hq_pr : Nat.Prime u.minFac := Nat.minFac_prime hu_ne1
  have hq_dvd_x : u.minFac ∣ x.natAbs := hmul ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd u) d
  have hd_le_q : d ≤ u.minFac := h_min ▸ Nat.minFac_le_of_dvd hq_pr.two_le hq_dvd_x
  have hq_le_u : u.minFac ≤ u := Nat.minFac_le (by linarith)
  have hd_le_u : d ≤ u := le_trans hd_le_q hq_le_u
  calc d * d ≤ d * u := Nat.mul_le_mul_left d hd_le_u
    _ = x.natAbs := hmul

/-- **Pre-Onset Rejection Theorem on `ℤ` (`0` `omega`):**
    If `x = d * Z_ℤ` with `2 ≤ |Z_ℤ| < d` (`d` prime), then `x` is strictly owned by a smaller
    P-ven channel `r = Z_ℤ.natAbs.minFac < d` and NEVER belongs to `inSignedPvenComp d`. -/
theorem preOnset_owned_by_smaller_pven {d : ℕ} (hd : Nat.Prime d) (Z : ℤ)
    (hZ_ge : 2 ≤ Z.natAbs) (hZ_lt : Z.natAbs < d) :
    let x : ℤ := (d : ℤ) * Z
    let r : ℕ := Z.natAbs.minFac
    Nat.Prime r ∧ r < d ∧ inSignedPvenComp r x := by
  dsimp only
  set x : ℤ := (d : ℤ) * Z
  set r : ℕ := Z.natAbs.minFac
  have hZ_ne_one : Z.natAbs ≠ 1 := ne_of_gt (lt_of_lt_of_le Nat.one_lt_two hZ_ge)
  have hr_prime : Nat.Prime r := Nat.minFac_prime hZ_ne_one
  have hr_le_Z : r ≤ Z.natAbs := Nat.minFac_le (lt_of_lt_of_le Nat.zero_lt_two hZ_ge)
  have hr_lt_d : r < d := lt_of_le_of_lt hr_le_Z hZ_lt
  have hx_abs : x.natAbs = d * Z.natAbs := by
    dsimp only [x]; rw [Int.natAbs_mul, Int.natAbs_natCast]
  have hr_dvd_x : r ∣ x.natAbs := by
    rw [hx_abs]; exact dvd_mul_of_dvd_right (Nat.minFac_dvd Z.natAbs) d
  have hx_min_le_r : x.natAbs.minFac ≤ r := Nat.minFac_le_of_dvd hr_prime.two_le hr_dvd_x
  have hx_ne_one : x.natAbs ≠ 1 := by
    rw [hx_abs]
    have h_prod : 2 * 2 ≤ d * Z.natAbs := Nat.mul_le_mul hd.two_le hZ_ge
    linarith
  have hmin_prime : Nat.Prime x.natAbs.minFac := Nat.minFac_prime hx_ne_one
  have hmin_dvd : x.natAbs.minFac ∣ d * Z.natAbs := hx_abs ▸ Nat.minFac_dvd x.natAbs
  have hr_le_xmin : r ≤ x.natAbs.minFac := by
    rcases hmin_prime.dvd_mul.mp hmin_dvd with hdvd_d | hdvd_Z
    · have h_eq_d : x.natAbs.minFac = d :=
        (Nat.dvd_prime hd).mp hdvd_d |>.resolve_left hmin_prime.ne_one
      rw [h_eq_d]; exact le_of_lt hr_lt_d
    · exact Nat.minFac_le_of_dvd hmin_prime.two_le hdvd_Z
  have hmin_eq : x.natAbs.minFac = r := le_antisymm hx_min_le_r hr_le_xmin
  have hr_lt_x : r < x.natAbs := by
    rw [hx_abs]
    calc r < d := hr_lt_d
      _ = d * 1 := (Nat.mul_one d).symm
      _ < d * Z.natAbs := Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le Nat.one_lt_two hZ_ge) hd.pos
  exact ⟨hr_prime, hr_lt_d, ⟨hr_lt_x, hmin_eq⟩⟩

-- ============================================================================
-- SECTION 2: NEGATIVE PSEUDOPRIME & MANDATORY `i`-COFACTOR IN `S` (`R * S^2 * C^3`)
-- ============================================================================

/-- **Negative PseudoPrime / Square-Contributor `i`-Cofactor Theorem (`R * S^2 * C^3` in `ℤ` vs. `GaussInt`):**
    1. **Real-`ℤ` Non-Square Obstruction:** For any `R, S, C ≥ 1`, no real integer `S_Z : ℤ`
       satisfies `R * S_Z^2 * C^3 = -(R * S^2 * C^3)` (in particular, negative squares `-S^2`
       behave like square-root-irreducible primes inside `ℤ`).
    2. **Mandatory `i`-Cofactor in `S` over `GaussInt` (`ℤ[i]`):** Any `S_G : GaussInt` solving
       `⟨R, 0⟩ * S_G^2 * ⟨C, 0⟩^3 = ⟨-(R * S^2 * C^3), 0⟩` MUST lie purely on the imaginary axis
       (`S_G.re = 0 ∧ S_G.im.natAbs = S`), i.e., `S_G = ±(gaussI * ⟨S, 0⟩)`!
    3. **Exact Gaussian RSC Realization:** `S_G = gaussI * ⟨S, 0⟩` satisfies
       `⟨R, 0⟩ * (gaussI * ⟨S, 0⟩)^2 * ⟨C, 0⟩^3 = ⟨-(R * S^2 * C^3), 0⟩`.
    4. **Cube vs. Square Sign Dichotomy:** Negative cubes stay real via `(-C)^3 = -C^3`,
       whereas negative square contributors force the `i`-cofactor into the `S`-slot of `RSC`. -/
theorem neg_rsc_square_contributor_forces_imag_S_cofactor {R S C : ℕ}
    (hR : 1 ≤ R) (hS : 1 ≤ S) (hC : 1 ≤ C) :
    (∀ S_Z : ℤ, (R : ℤ) * S_Z ^ 2 * (C : ℤ) ^ 3 ≠ -((R * S ^ 2 * C ^ 3 : ℕ) : ℤ)) ∧
    (∀ S_G : GaussInt,
      (⟨(R : ℤ), 0⟩ : GaussInt) * S_G ^ 2 * (⟨(C : ℤ), 0⟩ : GaussInt) ^ 3 =
        ⟨-((R * S ^ 2 * C ^ 3 : ℕ) : ℤ), 0⟩ →
      S_G.re = 0 ∧ S_G.im.natAbs = S) ∧
    ((⟨(R : ℤ), 0⟩ : GaussInt) * (gaussI * ⟨(S : ℤ), 0⟩) ^ 2 * (⟨(C : ℤ), 0⟩ : GaussInt) ^ 3 =
      ⟨-((R * S ^ 2 * C ^ 3 : ℕ) : ℤ), 0⟩) ∧
    ((-(C : ℤ)) ^ 3 = -((C ^ 3 : ℕ) : ℤ)) := by
  have hRZ : (1 : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR
  have hSZ : (1 : ℤ) ≤ (S : ℤ) := by exact_mod_cast hS
  have hCZ : (1 : ℤ) ≤ (C : ℤ) := by exact_mod_cast hC
  have hC3Z : (1 : ℤ) ≤ (C : ℤ) ^ 3 := by exact_mod_cast Nat.one_le_pow 3 C hC
  have hRC3_pos : (0 : ℤ) < (R : ℤ) * (C : ℤ) ^ 3 := by nlinarith
  have hS2_pos : (0 : ℤ) < (S : ℤ) ^ 2 := by nlinarith
  have hcastN : ((R * S ^ 2 * C ^ 3 : ℕ) : ℤ) = (R : ℤ) * (S : ℤ) ^ 2 * (C : ℤ) ^ 3 := by
    push_cast; ring
  have hCpow : (⟨(C : ℤ), 0⟩ : GaussInt) ^ 3 = ⟨(C : ℤ) ^ 3, 0⟩ := by
    rw [pow_succ, pow_two]
    ext <;> (simp only [gauss_mul_re, gauss_mul_im]; ring)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S_Z hEq
    rw [hcastN] at hEq
    have hnn : 0 ≤ (R : ℤ) * S_Z ^ 2 * (C : ℤ) ^ 3 := by nlinarith [sq_nonneg S_Z]
    have hneg : -((R : ℤ) * (S : ℤ) ^ 2 * (C : ℤ) ^ 3) < 0 := by nlinarith
    linarith
  · intro S_G hEq
    rw [hCpow, pow_two] at hEq
    have hre := congrArg GaussInt.re hEq
    have him := congrArg GaussInt.im hEq
    simp only [gauss_mul_re, gauss_mul_im, hcastN] at hre him
    have hre_fac : ((R : ℤ) * (C : ℤ) ^ 3) * (S_G.re ^ 2 - S_G.im ^ 2) =
        ((R : ℤ) * (C : ℤ) ^ 3) * (-((S : ℤ) ^ 2)) := by linarith
    have him_fac : ((R : ℤ) * (C : ℤ) ^ 3) * (2 * S_G.re * S_G.im) =
        ((R : ℤ) * (C : ℤ) ^ 3) * 0 := by linarith
    have hre_c : S_G.re ^ 2 - S_G.im ^ 2 = -((S : ℤ) ^ 2) :=
      mul_left_cancel₀ (ne_of_gt hRC3_pos) hre_fac
    have him_c : 2 * S_G.re * S_G.im = 0 :=
      mul_left_cancel₀ (ne_of_gt hRC3_pos) him_fac
    have him_ne : S_G.im ≠ 0 := by
      intro him0
      rw [him0] at hre_c
      nlinarith [sq_nonneg S_G.re]
    have hre0 : S_G.re = 0 := by
      rcases mul_eq_zero.mp him_c with h2r | him0
      · linarith
      · exact absurd him0 him_ne
    rw [hre0] at hre_c
    have him_sq : S_G.im ^ 2 = (S : ℤ) ^ 2 := by linarith
    have habs_sq : (S_G.im.natAbs : ℤ) ^ 2 = (S : ℤ) ^ 2 := by
      rw [Int.natAbs_sq, him_sq]
    have habs_nat : S_G.im.natAbs * S_G.im.natAbs = S * S := by
      have hmulZ : (S_G.im.natAbs : ℤ) * (S_G.im.natAbs : ℤ) = (S : ℤ) * (S : ℤ) := by
        rw [← sq, ← sq, habs_sq]
      exact_mod_cast hmulZ
    have habs_eq : S_G.im.natAbs = S := by
      rcases lt_trichotomy S_G.im.natAbs S with hlt | heq | hgt
      · exfalso; exact absurd habs_nat (ne_of_lt (Nat.mul_lt_mul'' hlt hlt))
      · exact heq
      · exfalso; exact absurd habs_nat (ne_of_gt (Nat.mul_lt_mul'' hgt hgt))
    exact ⟨hre0, habs_eq⟩
  · rw [hCpow, mul_pow, pow_two gaussI, gaussI_sq, pow_two]
    ext <;> (simp only [gauss_mul_re, gauss_mul_im, gauss_neg_re, gauss_neg_im,
      gauss_one_re, gauss_one_im, hcastN]; ring)
  · push_cast; ring

-- ============================================================================
-- SECTION 3: 7-WAY EXACT P-VEN CLASSIFIER, SOUNDNESS & `#020` PULSE LINK (`v1.13.1`)
-- ============================================================================

/-- Seven-way exact signed P-ven classification splitting `.candidateTailHit` into
    `.cofactorSmallerPven` (`minFac |Q| < d`) versus true first-owner `.ownedPvenTailHit`. -/
inductive SignedPvenExactClass : Type
  | bangZeroAbsorber    : SignedPvenExactClass
  | unitHyperplane      : SignedPvenExactClass
  | offRayNonMultiple   : SignedPvenExactClass
  | signedPrimeSeed     : SignedPvenExactClass
  | preOnsetRedundant   : SignedPvenExactClass
  | cofactorSmallerPven : SignedPvenExactClass
  | ownedPvenTailHit    : SignedPvenExactClass
  deriving DecidableEq, Repr

/-- Executable 7-way signed P-ven classifier with explicit `d < 2` `!0` guard. -/
def classifySignedPvenExactExec (d : Nat) (x : Int) : SignedPvenExactClass :=
  if x = 0 then
    .bangZeroAbsorber
  else if x.natAbs = 1 then
    .unitHyperplane
  else if d < 2 then
    .offRayNonMultiple
  else
    let sig := signedQRSignatureOf x d
    if sig.remainder = 0 then
      if sig.quotient.natAbs = 1 then
        .signedPrimeSeed
      else if sig.quotient.natAbs < d then
        .preOnsetRedundant
      else if sig.quotient.natAbs.minFac < d then
        .cofactorSmallerPven
      else
        .ownedPvenTailHit
    else
      .offRayNonMultiple

/-- Exact Classifier Soundness Theorem: for any prime `d`,
    `classifySignedPvenExactExec d x = .ownedPvenTailHit <-> inSignedPvenComp d x`. -/
theorem classifySignedPvenExactExec_eq_owned_iff {d : Nat} (hd : Nat.Prime d) (x : Int) :
    classifySignedPvenExactExec d x = .ownedPvenTailHit <-> inSignedPvenComp d x := by
  have hd_pos : 0 < d := hd.pos
  have hd_not_lt2 : Not (d < 2) := not_lt.mpr hd.two_le
  have h_rec := reconstruct_signedQRSignatureOf x d hd_pos
  set sig := signedQRSignatureOf x d
  apply Iff.intro
  . intro h_cls
    unfold classifySignedPvenExactExec at h_cls
    by_cases hx0 : x = 0
    . rw [ite_eq_left hx0] at h_cls; cases h_cls
    . rw [ite_eq_right hx0] at h_cls
      by_cases hx1 : x.natAbs = 1
      . rw [ite_eq_left hx1] at h_cls; cases h_cls
      . rw [ite_eq_right hx1, ite_eq_right hd_not_lt2] at h_cls
        dsimp only at h_cls
        by_cases hr0 : sig.remainder = 0
        . rw [ite_eq_left hr0] at h_cls
          by_cases hq1 : sig.quotient.natAbs = 1
          . rw [ite_eq_left hq1] at h_cls; cases h_cls
          . rw [ite_eq_right hq1] at h_cls
            by_cases hq_lt : sig.quotient.natAbs < d
            . rw [ite_eq_left hq_lt] at h_cls; cases h_cls
            . rw [ite_eq_right hq_lt] at h_cls
              by_cases hmin_lt : sig.quotient.natAbs.minFac < d
              . rw [ite_eq_left hmin_lt] at h_cls; cases h_cls
              . have hd_le_q : d <= sig.quotient.natAbs := le_of_not_gt hq_lt
                have hd_le_qmin : d <= sig.quotient.natAbs.minFac := le_of_not_gt hmin_lt
                unfold reconstructSignedCoord at h_rec
                have hx_prod : x = sig.quotient * (d : Int) := by
                  change sig.quotient * (d : Int) + (sig.remainder : Int) = x at h_rec
                  rw [hr0, Nat.cast_zero, add_zero] at h_rec
                  exact h_rec.symm
                have hx_abs : x.natAbs = sig.quotient.natAbs * d := by
                  rw [hx_prod, Int.natAbs_mul, Int.natAbs_natCast]
                have hd_lt_abs : d < x.natAbs := by
                  rw [hx_abs]
                  calc
                    d = 1 * d := (Nat.one_mul d).symm
                    _ < d * d := Nat.mul_lt_mul_of_pos_right hd.one_lt hd_pos
                    _ <= sig.quotient.natAbs * d := Nat.mul_le_mul_right d hd_le_q
                have hd_dvd_abs : Dvd.dvd d x.natAbs := by
                  rw [hx_abs]
                  exact dvd_mul_left d sig.quotient.natAbs
                have hmin_le_d : x.natAbs.minFac <= d :=
                  Nat.minFac_le_of_dvd hd.two_le hd_dvd_abs
                have hx_min_prime : Nat.Prime x.natAbs.minFac := Nat.minFac_prime hx1
                have hx_min_dvd : Dvd.dvd x.natAbs.minFac (sig.quotient.natAbs * d) := by
                  rw [<- hx_abs]
                  exact Nat.minFac_dvd x.natAbs
                have hd_le_xmin : d <= x.natAbs.minFac := by
                  cases hx_min_prime.dvd_mul.mp hx_min_dvd with
                  | inl hdvd_q =>
                    exact le_trans hd_le_qmin (Nat.minFac_le_of_dvd hx_min_prime.two_le hdvd_q)
                  | inr hdvd_d =>
                    have h_eq : x.natAbs.minFac = d :=
                      (Nat.dvd_prime hd).mp hdvd_d |>.resolve_left hx_min_prime.ne_one
                    rw [h_eq]
                exact And.intro hd_lt_abs (le_antisymm hmin_le_d hd_le_xmin)
        . rw [ite_eq_right hr0] at h_cls; cases h_cls
  . intro h_in
    have h_gt := h_in.1
    have h_min := h_in.2
    have hx0 : Ne x 0 := by
      intro h0; exact zero_not_inSignedPvenComp d (h0 ▸ h_in)
    have hx1 : Ne x.natAbs 1 := by
      intro h1; rw [h1] at h_gt; exact not_lt_of_ge hd.two_le (lt_trans h_gt Nat.one_lt_two)
    have hd_dvd_abs : Dvd.dvd d x.natAbs := by
      rw [<- h_min]; exact Nat.minFac_dvd x.natAbs
    have hd_dvd_x : Dvd.dvd (d : Int) x := Int.ofNat_dvd_left.mpr hd_dvd_abs
    rcases hd_dvd_x with ⟨k, hk⟩
    have h_sig_rem0 : sig.remainder = 0 := by
      unfold sig signedQRSignatureOf
      rw [ite_eq_right (Nat.ne_of_gt hd_pos)]
      dsimp only
      rw [hk, mul_comm (d : Int) k, Int.mul_emod_left]
      rfl
    unfold reconstructSignedCoord at h_rec
    have hx_prod : x = sig.quotient * (d : Int) := by
      change sig.quotient * (d : Int) + (sig.remainder : Int) = x at h_rec
      rw [h_sig_rem0, Nat.cast_zero, add_zero] at h_rec
      exact h_rec.symm
    have hx_abs : x.natAbs = d * sig.quotient.natAbs := by
      rw [hx_prod, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
    have hq_ne1 : Ne sig.quotient.natAbs 1 := by
      intro h1; rw [h1, Nat.mul_one] at hx_abs; rw [hx_abs] at h_gt; exact lt_irrefl d h_gt
    have hq_not_lt : Not (sig.quotient.natAbs < d) := by
      intro hlt
      by_cases hq0 : sig.quotient.natAbs = 0
      . rw [hq0, Nat.mul_zero] at hx_abs
        exact hx0 (Int.natAbs_eq_zero.mp hx_abs)
      . have hq_pos : 0 < sig.quotient.natAbs := Nat.pos_of_ne_zero hq0
        have hq_ge2 : 2 <= sig.quotient.natAbs := by
          cases eq_or_lt_of_le (Nat.succ_le_of_lt hq_pos) with
          | inl h_eq1 => exact False.elim (hq_ne1 h_eq1.symm)
          | inr h_gt1 => exact Nat.succ_le_of_lt h_gt1
        have h_pre := preOnset_owned_by_smaller_pven hd sig.quotient hq_ge2 hlt
        have h_eq_x : (d : Int) * sig.quotient = x := by rw [hx_prod]; ring
        have h_min_r : x.natAbs.minFac = sig.quotient.natAbs.minFac := by
          have hin_r := h_pre.2.2
          rw [h_eq_x] at hin_r
          exact hin_r.2
        have hr_lt_d : sig.quotient.natAbs.minFac < d := h_pre.2.1
        rw [<- h_min_r, h_min] at hr_lt_d
        exact lt_irrefl d hr_lt_d
    have hq_min_not_lt : Not (sig.quotient.natAbs.minFac < d) := by
      intro hmin_lt
      have hq_ge_d : d <= sig.quotient.natAbs := le_of_not_gt hq_not_lt
      have hq_ne1' : Ne sig.quotient.natAbs 1 := ne_of_gt (lt_of_lt_of_le hd.one_lt hq_ge_d)
      have hq_min_prime : Nat.Prime sig.quotient.natAbs.minFac := Nat.minFac_prime hq_ne1'
      have hq_min_dvd_x : Dvd.dvd sig.quotient.natAbs.minFac x.natAbs := by
        rw [hx_abs]
        exact dvd_mul_of_dvd_right (Nat.minFac_dvd sig.quotient.natAbs) d
      have h_le : x.natAbs.minFac <= sig.quotient.natAbs.minFac :=
        Nat.minFac_le_of_dvd hq_min_prime.two_le hq_min_dvd_x
      rw [h_min] at h_le
      exact not_lt_of_ge h_le hmin_lt
    unfold classifySignedPvenExactExec
    rw [ite_eq_right hx0, ite_eq_right hx1, ite_eq_right hd_not_lt2]
    dsimp only
    rw [ite_eq_left h_sig_rem0, ite_eq_right hq_ne1, ite_eq_right hq_not_lt, ite_eq_right hq_min_not_lt]

/-- Stage-2 `#020` `UnifiedPrimeCarrier` Pulse Link:
    Every `.signedPrimeSeed` hit on a prime channel `d` has magnitude `|x| = d` belonging
    directly to `#020`'s single prime carrier `UnifiedPrimeCarrier`. -/
theorem classifySignedPvenExactExec_seed_mem_unifiedPrimeCarrier
    {d : Nat} (hd : Nat.Prime d) (x : Int)
    (h_seed : classifySignedPvenExactExec d x = .signedPrimeSeed) :
    x.natAbs = d /\
    Membership.mem PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier x.natAbs := by
  have hd_pos : 0 < d := hd.pos
  have hd_not_lt2 : Not (d < 2) := not_lt.mpr hd.two_le
  have h_rec := reconstruct_signedQRSignatureOf x d hd_pos
  set sig := signedQRSignatureOf x d
  unfold classifySignedPvenExactExec at h_seed
  by_cases hx0 : x = 0
  . rw [ite_eq_left hx0] at h_seed; cases h_seed
  . rw [ite_eq_right hx0] at h_seed
    by_cases hx1 : x.natAbs = 1
    . rw [ite_eq_left hx1] at h_seed; cases h_seed
    . rw [ite_eq_right hx1, ite_eq_right hd_not_lt2] at h_seed
      dsimp only at h_seed
      by_cases hr0 : sig.remainder = 0
      . rw [ite_eq_left hr0] at h_seed
        by_cases hq1 : sig.quotient.natAbs = 1
        . unfold reconstructSignedCoord at h_rec
          have hx_prod : x = sig.quotient * (d : Int) := by
            change sig.quotient * (d : Int) + (sig.remainder : Int) = x at h_rec
            rw [hr0, Nat.cast_zero, add_zero] at h_rec
            exact h_rec.symm
          have hx_abs : x.natAbs = d := by
            rw [hx_prod, Int.natAbs_mul, Int.natAbs_natCast, hq1, Nat.one_mul]
          refine And.intro hx_abs ?_
          rw [hx_abs]
          exact hd
        . rw [ite_eq_right hq1] at h_seed
          by_cases hq_lt : sig.quotient.natAbs < d
          . rw [ite_eq_left hq_lt] at h_seed; cases h_seed
          . rw [ite_eq_right hq_lt] at h_seed
            by_cases hmin_lt : sig.quotient.natAbs.minFac < d
            . rw [ite_eq_left hmin_lt] at h_seed; cases h_seed
            . rw [ite_eq_right hmin_lt] at h_seed; cases h_seed
      . rw [ite_eq_right hr0] at h_seed; cases h_seed

end

#print axioms inSignedPvenComp_neg_iff
#print axioms inPosPvenComp_iff_neg_inNegPvenComp
#print axioms signedPvenComp_disjoint
#print axioms zero_not_inSignedPvenComp
#print axioms sq_le_natAbs_of_inSignedPvenComp
#print axioms preOnset_owned_by_smaller_pven
#print axioms neg_rsc_square_contributor_forces_imag_S_cofactor
#print axioms classifySignedPvenExactExec_eq_owned_iff
#print axioms classifySignedPvenExactExec_seed_mem_unifiedPrimeCarrier

end ExactFlickerTheorem.ExactSpecies.SignedPvenDefinitions
