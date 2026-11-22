module

public import Topologies.Domains.NaturalNumbers

set_option autoImplicit false

namespace ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains

@[expose] public section

-- ============================================================================
-- SECTION 1: CARRIER-PRESERVING SIGNED INTEGER FIBER (`SignedNatPoint`)
-- ============================================================================

/-- Lossless signed-magnitude coordinate binding `ℤ` to the singular Stage-2 `ℕ` prime carrier via `mag = x.natAbs`. -/
structure SignedNatPoint where
  sign : ℤ
  mag : ℕ
  deriving DecidableEq, Repr

/-- Canonical projection `ℤ → SignedNatPoint` preserving exact sign `∈ {-1, 0, +1}` and `ℕ` magnitude. -/
def signedNatPointOfInt (x : ℤ) : SignedNatPoint :=
  { sign := if x < 0 then -1 else if x = 0 then 0 else 1
    mag := x.natAbs }

/-- Exact reconstruction `SignedNatPoint → ℤ`. -/
def reconstructInt (p : SignedNatPoint) : ℤ :=
  p.sign * (p.mag : ℤ)

/-- Sign-flipping reflection `x ↦ -x` on `SignedNatPoint`. -/
def negPoint (p : SignedNatPoint) : SignedNatPoint :=
  { sign := -p.sign, mag := p.mag }

theorem signedNatPoint_reconstruct (x : ℤ) :
    reconstructInt (signedNatPointOfInt x) = x := by
  unfold reconstructInt signedNatPointOfInt
  split_ifs with hlt heq
  · have hneg : (x.natAbs : ℤ) = -x := Int.ofNat_natAbs_of_nonpos hlt.le
    rw [hneg]; ring
  · rw [heq]; simp
  · have hpos : (0 : ℤ) ≤ x := le_of_not_gt hlt
    have hnn : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg hpos
    rw [hnn]; ring

theorem signedNatPoint_mag_eq_natAbs (x : ℤ) :
    (signedNatPointOfInt x).mag = x.natAbs := rfl

theorem signedNatPoint_neg_involutive (x : ℤ) :
    reconstructInt (negPoint (signedNatPointOfInt x)) = -x := by
  have h := signedNatPoint_reconstruct x
  unfold reconstructInt at h
  unfold reconstructInt negPoint
  linarith

-- ============================================================================
-- SECTION 2: SIGNED `χ_4` CHARACTER & PROMOTED `SignedRootSquareFiber`
-- ============================================================================

/-- Bilateral odd Dirichlet character `χ_4 : ℤ → ℤ` (`0` on evens, `+1` on `4k + 1`, `-1` on `4k + 3`). -/
def chi4Int (x : ℤ) : ℤ :=
  if x % 2 = 0 then 0
  else if x % 4 = 1 then 1
  else -1

theorem chi4Int_natCast (n : ℕ) :
    chi4Int (n : ℤ) = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 := by
  unfold chi4Int
  have h2 : ((n : ℤ) % 2 = 0) ↔ (n % 2 = 0) := by exact_mod_cast Iff.rfl
  have h4 : ((n : ℤ) % 4 = 1) ↔ (n % 4 = 1) := by exact_mod_cast Iff.rfl
  simp only [h2, h4]

theorem chi4Int_neg (x : ℤ) : chi4Int (-x) = -chi4Int x := by
  unfold chi4Int
  have h2iff : (-x) % 2 = 0 ↔ x % 2 = 0 := by
    rw [← Int.dvd_iff_emod_eq_zero, ← Int.dvd_iff_emod_eq_zero, Int.dvd_neg]
  by_cases h2 : x % 2 = 0
  · have h2' : (-x) % 2 = 0 := h2iff.mpr h2
    simp only [h2, h2', ↓reduceIte, neg_zero]
  · have h2' : (-x) % 2 ≠ 0 := fun h => h2 (h2iff.mp h)
    have h4lt : x % 4 < 4 := Int.emod_lt_of_pos x (by norm_num)
    have h4nn : 0 ≤ x % 4 := Int.emod_nonneg x (by norm_num)
    have hdm4 : 4 * (x / 4) + x % 4 = x := Int.mul_ediv_add_emod x 4
    have hmod_odd : x % 4 = 1 ∨ x % 4 = 3 := by
      have hnot0 : x % 4 ≠ 0 := fun h0 => h2 (by
        have hd4 : (4 : ℤ) ∣ x := Int.dvd_of_emod_eq_zero h0
        exact Int.emod_eq_zero_of_dvd (dvd_trans (by norm_num : (2 : ℤ) ∣ 4) hd4))
      have hnot2 : x % 4 ≠ 2 := fun h2' => h2 (by
        have hx : x = 2 * (2 * (x / 4) + 1) := by linarith
        exact Int.emod_eq_zero_of_dvd ⟨2 * (x / 4) + 1, hx⟩)
      have hcases : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by
        set r := (x % 4).toNat
        have hr_eq : (r : ℤ) = x % 4 := Int.toNat_of_nonneg h4nn
        have hr_lt : r < 4 := by exact_mod_cast (hr_eq ▸ h4lt)
        rcases r with _ | _ | _ | _ | r'
        · exact Or.inl hr_eq.symm
        · exact Or.inr (Or.inl hr_eq.symm)
        · exact Or.inr (Or.inr (Or.inl hr_eq.symm))
        · exact Or.inr (Or.inr (Or.inr hr_eq.symm))
        · linarith
      rcases hcases with h | h | h | h
      · exact absurd h hnot0
      · exact Or.inl h
      · exact absurd h hnot2
      · exact Or.inr h
    rcases hmod_odd with h1 | h3
    · have hneg4 : (-x) % 4 = 3 := by
        have hdecomp : -x = 3 + (-(x / 4) - 1) * 4 := by linarith
        rw [hdecomp, Int.add_mul_emod_self_right]
        norm_num
      simp only [h2, h2', h1, hneg4, ↓reduceIte]
      norm_num
    · have hneg4 : (-x) % 4 = 1 := by
        have hdecomp : -x = 1 + (-(x / 4) - 1) * 4 := by linarith
        rw [hdecomp, Int.add_mul_emod_self_right]
        norm_num
      simp only [h2, h2', h3, hneg4, ↓reduceIte]
      norm_num

/-- Non-canceling odd Dirichlet theta weight under signed root reflection `n ↦ -n`. -/
theorem chi4_weighted_root_even_under_q1_flip (n : ℤ) :
    (-n) * chi4Int (-n) = n * chi4Int n := by
  rw [chi4Int_neg]; ring

/-- **Promoted `SignedRootSquareFiber` (Stage 10 `#119` → Stage 1 `Topologies/Domains/`):**
    4-state signed square-root fiber `{±n} × {±n}` carrying First-Clock root orientation `q1Sign`
    and Second-Clock square position sign `q2Sign`. -/
structure SignedRootSquareFiber where
  rootMag : ℕ
  q1Sign : ℤ
  q2Sign : ℤ
  hq1 : q1Sign = 1 ∨ q1Sign = -1
  hq2 : q2Sign = 1 ∨ q2Sign = -1
  deriving DecidableEq, Repr

/-- Signed root reconstructed from First-Clock quotient orientation `σ = q1Sign ∈ {-1, +1}`. -/
def signedRootVal (f : SignedRootSquareFiber) : ℤ :=
  f.q1Sign * (f.rootMag : ℤ)

/-- Signed square position reconstructed from Second-Clock orientation `q2Sign ∈ {-1, +1}`. -/
def signedSquarePos (f : SignedRootSquareFiber) : ℤ :=
  f.q2Sign * ((f.rootMag * f.rootMag : ℕ) : ℤ)

/-- Bilinear product `(q1Sign * rootMag) * (q2Sign * rootMag)` preserved from `#119`. -/
def signedFiberProduct (f : SignedRootSquareFiber) : ℤ :=
  (f.q1Sign * (f.rootMag : ℤ)) * (f.q2Sign * (f.rootMag : ℤ))

/-- Canonical 4-state signed root fiber list over magnitude `q : ℕ`. -/
def canonicalFourStateRootFibers (q : ℕ) : List SignedRootSquareFiber :=
  [ { rootMag := q, q1Sign :=  1, q2Sign :=  1, hq1 := Or.inl rfl, hq2 := Or.inl rfl },
    { rootMag := q, q1Sign :=  1, q2Sign := -1, hq1 := Or.inl rfl, hq2 := Or.inr rfl },
    { rootMag := q, q1Sign := -1, q2Sign :=  1, hq1 := Or.inr rfl, hq2 := Or.inl rfl },
    { rootMag := q, q1Sign := -1, q2Sign := -1, hq1 := Or.inr rfl, hq2 := Or.inr rfl } ]

theorem root_sq_absorbs_q1Sign (f : SignedRootSquareFiber) :
    signedRootVal f * signedRootVal f = ((f.rootMag * f.rootMag : ℕ) : ℤ) := by
  unfold signedRootVal
  push_cast
  rcases f.hq1 with h | h <;> rw [h] <;> ring

-- ============================================================================
-- SECTION 3: NATIVE GAUSSIAN INTEGERS `GaussInt` (`ℤ[i]`, `0` `ℝ`/`ℂ` IMPORTS)
-- ============================================================================

/-- **Promoted Native Gaussian Integers `ℤ[i]` (`0` `ℝ`/`ℂ` imports):**
    Discrete 2D integer ring bridging `ℤ` to `ℂ` via `gaussIntToComplex : GaussInt →+* ℂ`. -/
@[ext]
structure GaussInt where
  re : ℤ
  im : ℤ
  deriving DecidableEq, Repr

def gaussZero : GaussInt := ⟨0, 0⟩
def gaussOne  : GaussInt := ⟨1, 0⟩
def gaussI    : GaussInt := ⟨0, 1⟩
def gaussConj (z : GaussInt) : GaussInt := ⟨z.re, -z.im⟩
def gaussNormSq (z : GaussInt) : ℤ := z.re * z.re + z.im * z.im

instance : Zero GaussInt := ⟨gaussZero⟩
instance : One GaussInt := ⟨gaussOne⟩
instance : Add GaussInt := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg GaussInt := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub GaussInt := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Mul GaussInt := ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩

@[simp] theorem gauss_zero_re : (0 : GaussInt).re = 0 := rfl
@[simp] theorem gauss_zero_im : (0 : GaussInt).im = 0 := rfl
@[simp] theorem gauss_one_re : (1 : GaussInt).re = 1 := rfl
@[simp] theorem gauss_one_im : (1 : GaussInt).im = 0 := rfl
@[simp] theorem gauss_add_re (a b : GaussInt) : (a + b).re = a.re + b.re := rfl
@[simp] theorem gauss_add_im (a b : GaussInt) : (a + b).im = a.im + b.im := rfl
@[simp] theorem gauss_neg_re (a : GaussInt) : (-a).re = -a.re := rfl
@[simp] theorem gauss_neg_im (a : GaussInt) : (-a).im = -a.im := rfl
@[simp] theorem gauss_sub_re (a b : GaussInt) : (a - b).re = a.re - b.re := rfl
@[simp] theorem gauss_sub_im (a b : GaussInt) : (a - b).im = a.im - b.im := rfl
@[simp] theorem gauss_mul_re (a b : GaussInt) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] theorem gauss_mul_im (a b : GaussInt) : (a * b).im = a.re * b.im + a.im * b.re := rfl

instance : CommRing GaussInt where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

theorem gaussI_sq : gaussI * gaussI = -1 := by
  ext <;> simp [gaussI]

theorem gaussI_pow_four : gaussI ^ 4 = 1 := by
  have h2 : gaussI * gaussI = -1 := gaussI_sq
  calc gaussI ^ 4 = (gaussI * gaussI) * (gaussI * gaussI) := by ring
    _ = (-1 : GaussInt) * (-1 : GaussInt) := by rw [h2]
    _ = 1 := by ring

theorem gaussConj_involutive (z : GaussInt) : gaussConj (gaussConj z) = z := by
  ext <;> simp [gaussConj]

theorem gaussConj_add (a b : GaussInt) : gaussConj (a + b) = gaussConj a + gaussConj b := by
  ext
  · simp [gaussConj]
  · simp [gaussConj]; ring

theorem gaussConj_mul (a b : GaussInt) : gaussConj (a * b) = gaussConj a * gaussConj b := by
  ext
  · simp [gaussConj]
  · simp [gaussConj]; ring

theorem gaussNormSq_mul (a b : GaussInt) :
    gaussNormSq (a * b) = gaussNormSq a * gaussNormSq b := by
  unfold gaussNormSq; simp; ring

/-- Discrete negative-square absorber inside `GaussInt`: `(0, ±n)^2 = (-n^2, 0)` in pure `ℤ[i]`. -/
theorem discrete_neg_square_absorber (n : ℕ) :
    (⟨0, (n : ℤ)⟩ : GaussInt) ^ 2 = ⟨-((n * n : ℕ) : ℤ), 0⟩ ∧
    (⟨0, -(n : ℤ)⟩ : GaussInt) ^ 2 = ⟨-((n * n : ℕ) : ℤ), 0⟩ := by
  constructor <;> (rw [sq]; ext <;> simp)

end

#print axioms signedNatPoint_reconstruct
#print axioms signedNatPoint_mag_eq_natAbs
#print axioms signedNatPoint_neg_involutive
#print axioms chi4Int_neg
#print axioms chi4_weighted_root_even_under_q1_flip
#print axioms root_sq_absorbs_q1Sign
#print axioms gaussI_sq
#print axioms gaussI_pow_four
#print axioms gaussConj_mul
#print axioms gaussNormSq_mul
#print axioms discrete_neg_square_absorber

end ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
