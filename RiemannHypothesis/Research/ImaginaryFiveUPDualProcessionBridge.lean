module

public import Topologies.GeometricTopologies
public import Topologies.Domains.SignedIntegerDomains
public import RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge
public import RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge
public import RiemannHypothesis.Research.ImaginaryNativeOmegaAndFlatteningBridge
public import RiemannHypothesis.Research.ImaginaryCubePhaseFTDMAndExactFlickerBridge
public import RiemannHypothesis.Research.ImaginaryLPFGPFOwnershipRulesBridge
public import RiemannHypothesis.Research.ImaginaryPvenWellOrderAndBurauGapBridge
public import RiemannHypothesis.Research.ImaginaryPrimePulseGeneratorBridge
public import RiemannHypothesis.Research.UnifiedColumnLatticeFPSKClockBridge
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryFiveUPDualProcessionBridge

@[expose] public section

open ExactFlickerTheorem.Topologies.GeometricTopologies ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (isqrtExec isqrtExec_spec)
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge
  ExactFlickerTheorem.RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge
  ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryCubePhaseFTDMAndExactFlickerBridge
  ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryLPFGPFOwnershipRulesBridge
  ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryPrimePulseGeneratorBridge
  ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryNativeOmegaAndFlatteningBridge
  ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryPvenWellOrderAndBurauGapBridge

/-! # 2D Imaginary 5UP Dual-Procession Bridge (`Unit`, `Inverse`, `Squares` & `R6-GUARD-P1`)
Pure-discrete algebraic bridge (`LAW-4`, `0` `ℝ`/`ℂ` imports): `GaussRat`/`EisenRat`, Hybrid 2D 5UP signatures,
`2D-C01`–`C05`, `|F_min| ≤ 2`, `2D-T9`, 1-bit chiral carries (`{1,-i}`/`{1,-ω}`), angular reciprocity (`4k`/`6k`),
signed procession transport (`J_{v²α}(vd) = v J_α(d)`), `#009` axis compatibility, `R6-GUARD-P1`, Squier seed & trichotomy. -/

-- SECTION 1: PURE-DISCRETE QUADRATIC RATIONALS (`GaussRat` & `EisenRat`)
private lemma rat_mul_inv (x y : ℚ) : (x * y)⁻¹ = x⁻¹ * y⁻¹ := by
  by_cases hx : x = 0; · subst hx; simp
  by_cases hy : y = 0; · subst hy; simp
  apply mul_left_cancel₀ (mul_ne_zero hx hy)
  calc (x * y) * (x * y)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero hx hy)
    _ = (x * x⁻¹) * (y * y⁻¹) := by rw [mul_inv_cancel₀ hx, mul_inv_cancel₀ hy, mul_one]
    _ = (x * y) * (x⁻¹ * y⁻¹) := by ring

private lemma rat_inv_pow (x : ℚ) (n : ℕ) : (x ^ n)⁻¹ = (x⁻¹) ^ n := by
  induction n with | zero => simp | succ k ih => rw [pow_succ, rat_mul_inv, ih, pow_succ]

@[ext] structure GaussRat where
  re : ℚ
  im : ℚ
  deriving DecidableEq, Repr
def gaussRatI : GaussRat := ⟨0, 1⟩
def gaussRatConj (z : GaussRat) : GaussRat := ⟨z.re, -z.im⟩
def gaussRatNormSq (z : GaussRat) : ℚ := z.re * z.re + z.im * z.im
def gaussRatOfInt (z : GaussInt) : GaussRat := ⟨(z.re : ℚ), (z.im : ℚ)⟩
def gaussRatScaleQ (q : ℚ) (z : GaussRat) : GaussRat := ⟨q * z.re, q * z.im⟩
def gaussRatInv (z : GaussRat) : GaussRat := gaussRatScaleQ (gaussRatNormSq z)⁻¹ (gaussRatConj z)

instance : Zero GaussRat := ⟨⟨0, 0⟩⟩
instance : One GaussRat := ⟨⟨1, 0⟩⟩
instance : Add GaussRat := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg GaussRat := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub GaussRat := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Mul GaussRat := ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
@[simp] theorem gaussRat_zero_re : (0 : GaussRat).re = 0 := rfl
@[simp] theorem gaussRat_zero_im : (0 : GaussRat).im = 0 := rfl
@[simp] theorem gaussRat_one_re : (1 : GaussRat).re = 1 := rfl
@[simp] theorem gaussRat_one_im : (1 : GaussRat).im = 0 := rfl
@[simp] theorem gaussRat_add_re (a b : GaussRat) : (a + b).re = a.re + b.re := rfl
@[simp] theorem gaussRat_add_im (a b : GaussRat) : (a + b).im = a.im + b.im := rfl
@[simp] theorem gaussRat_neg_re (a : GaussRat) : (-a).re = -a.re := rfl
@[simp] theorem gaussRat_neg_im (a : GaussRat) : (-a).im = -a.im := rfl
@[simp] theorem gaussRat_sub_re (a b : GaussRat) : (a - b).re = a.re - b.re := rfl
@[simp] theorem gaussRat_sub_im (a b : GaussRat) : (a - b).im = a.im - b.im := rfl
@[simp] theorem gaussRat_mul_re (a b : GaussRat) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] theorem gaussRat_mul_im (a b : GaussRat) : (a * b).im = a.re * b.im + a.im * b.re := rfl

instance : CommRing GaussRat where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := (by ext <;> simp <;> ring); zero_add _ := (by ext <;> simp); add_zero _ := (by ext <;> simp); add_comm _ _ := (by ext <;> simp <;> ring)
  neg_add_cancel _ := (by ext <;> simp); sub_eq_add_neg _ _ := (by ext <;> simp <;> ring); mul_assoc _ _ _ := (by ext <;> simp <;> ring); one_mul _ := (by ext <;> simp)
  mul_one _ := (by ext <;> simp); left_distrib _ _ _ := (by ext <;> simp <;> ring); right_distrib _ _ _ := (by ext <;> simp <;> ring); zero_mul _ := (by ext <;> simp); mul_zero _ := (by ext <;> simp); mul_comm _ _ := (by ext <;> simp <;> ring)

def gaussRatDiv (a b : GaussRat) : GaussRat := a * gaussRatInv b
theorem gaussRatScaleQ_mul_left (q : ℚ) (a b : GaussRat) : gaussRatScaleQ q (a * b) = gaussRatScaleQ q a * b := by ext <;> simp [gaussRatScaleQ] <;> ring
theorem gaussRatScaleQ_mul_scale (q r : ℚ) (a b : GaussRat) : gaussRatScaleQ q a * gaussRatScaleQ r b = gaussRatScaleQ (q * r) (a * b) := by ext <;> simp [gaussRatScaleQ] <;> ring
theorem gaussRatConj_mul (a b : GaussRat) : gaussRatConj (a * b) = gaussRatConj a * gaussRatConj b := by
  ext
  · simp [gaussRatConj]
  · simp [gaussRatConj]; ring
theorem gaussRatNormSq_mul (a b : GaussRat) : gaussRatNormSq (a * b) = gaussRatNormSq a * gaussRatNormSq b := by unfold gaussRatNormSq; simp; ring
theorem gaussRatNormSq_scaleQ (q : ℚ) (z : GaussRat) : gaussRatNormSq (gaussRatScaleQ q z) = q ^ 2 * gaussRatNormSq z := by unfold gaussRatNormSq gaussRatScaleQ; dsimp only; ring
theorem gaussRatOfInt_mul (a b : GaussInt) : gaussRatOfInt (a * b) = gaussRatOfInt a * gaussRatOfInt b := by ext <;> simp [gaussRatOfInt]
theorem gaussRatOfInt_normSq (z : GaussInt) : gaussRatNormSq (gaussRatOfInt z) = (gaussNormSq z : ℚ) := by unfold gaussRatNormSq gaussRatOfInt gaussNormSq; push_cast; ring
theorem gaussRatInv_mul {z : GaussRat} (hz : gaussRatNormSq z ≠ 0) : gaussRatInv z * z = 1 := by
  have hmul : gaussRatConj z * z = gaussRatScaleQ (gaussRatNormSq z) 1 := by
    ext
    · simp [gaussRatConj, gaussRatNormSq, gaussRatScaleQ]
    · simp [gaussRatConj, gaussRatNormSq, gaussRatScaleQ]; ring
  unfold gaussRatInv; rw [← gaussRatScaleQ_mul_left, hmul]; ext <;> simp [gaussRatScaleQ, inv_mul_cancel₀ hz]

@[ext] structure EisenRat where
  re : ℚ
  om : ℚ
  deriving DecidableEq, Repr
def eisenRatOmega : EisenRat := ⟨0, 1⟩
def eisenRatConj (z : EisenRat) : EisenRat := ⟨z.re - z.om, -z.om⟩
def eisenRatNormSq (z : EisenRat) : ℚ := z.re ^ 2 - z.re * z.om + z.om ^ 2
def eisenRatOfInt (z : EisenInt) : EisenRat := ⟨(z.re : ℚ), (z.om : ℚ)⟩
def eisenRatScaleQ (q : ℚ) (z : EisenRat) : EisenRat := ⟨q * z.re, q * z.om⟩
def eisenRatInv (z : EisenRat) : EisenRat := eisenRatScaleQ (eisenRatNormSq z)⁻¹ (eisenRatConj z)

instance : Zero EisenRat := ⟨⟨0, 0⟩⟩
instance : One EisenRat := ⟨⟨1, 0⟩⟩
instance : Add EisenRat := ⟨fun a b => ⟨a.re + b.re, a.om + b.om⟩⟩
instance : Neg EisenRat := ⟨fun a => ⟨-a.re, -a.om⟩⟩
instance : Sub EisenRat := ⟨fun a b => ⟨a.re - b.re, a.om - b.om⟩⟩
instance : Mul EisenRat := ⟨fun a b => ⟨a.re * b.re - a.om * b.om, a.re * b.om + a.om * b.re - a.om * b.om⟩⟩
@[simp] theorem eisenRat_zero_re : (0 : EisenRat).re = 0 := rfl
@[simp] theorem eisenRat_zero_om : (0 : EisenRat).om = 0 := rfl
@[simp] theorem eisenRat_one_re : (1 : EisenRat).re = 1 := rfl
@[simp] theorem eisenRat_one_om : (1 : EisenRat).om = 0 := rfl
@[simp] theorem eisenRat_add_re (a b : EisenRat) : (a + b).re = a.re + b.re := rfl
@[simp] theorem eisenRat_add_om (a b : EisenRat) : (a + b).om = a.om + b.om := rfl
@[simp] theorem eisenRat_neg_re (a : EisenRat) : (-a).re = -a.re := rfl
@[simp] theorem eisenRat_neg_om (a : EisenRat) : (-a).om = -a.om := rfl
@[simp] theorem eisenRat_sub_re (a b : EisenRat) : (a - b).re = a.re - b.re := rfl
@[simp] theorem eisenRat_sub_om (a b : EisenRat) : (a - b).om = a.om - b.om := rfl
@[simp] theorem eisenRat_mul_re (a b : EisenRat) : (a * b).re = a.re * b.re - a.om * b.om := rfl
@[simp] theorem eisenRat_mul_om (a b : EisenRat) : (a * b).om = a.re * b.om + a.om * b.re - a.om * b.om := rfl

instance : CommRing EisenRat where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := (by ext <;> simp <;> ring); zero_add _ := (by ext <;> simp); add_zero _ := (by ext <;> simp); add_comm _ _ := (by ext <;> simp <;> ring)
  neg_add_cancel _ := (by ext <;> simp); sub_eq_add_neg _ _ := (by ext <;> simp <;> ring); mul_assoc _ _ _ := (by ext <;> simp <;> ring); one_mul _ := (by ext <;> simp)
  mul_one _ := (by ext <;> simp); left_distrib _ _ _ := (by ext <;> simp <;> ring); right_distrib _ _ _ := (by ext <;> simp <;> ring); zero_mul _ := (by ext <;> simp); mul_zero _ := (by ext <;> simp); mul_comm _ _ := (by ext <;> simp <;> ring)

def eisenRatDiv (a b : EisenRat) : EisenRat := a * eisenRatInv b
theorem eisenRatScaleQ_mul_left (q : ℚ) (a b : EisenRat) : eisenRatScaleQ q (a * b) = eisenRatScaleQ q a * b := by ext <;> simp [eisenRatScaleQ] <;> ring
theorem eisenRatScaleQ_mul_scale (q r : ℚ) (a b : EisenRat) : eisenRatScaleQ q a * eisenRatScaleQ r b = eisenRatScaleQ (q * r) (a * b) := by ext <;> simp [eisenRatScaleQ] <;> ring
theorem eisenRatConj_mul (a b : EisenRat) : eisenRatConj (a * b) = eisenRatConj a * eisenRatConj b := by ext <;> simp [eisenRatConj] <;> ring
theorem eisenRatNormSq_mul (a b : EisenRat) : eisenRatNormSq (a * b) = eisenRatNormSq a * eisenRatNormSq b := by unfold eisenRatNormSq; simp; ring
theorem eisenRatNormSq_scaleQ (q : ℚ) (z : EisenRat) : eisenRatNormSq (eisenRatScaleQ q z) = q ^ 2 * eisenRatNormSq z := by unfold eisenRatNormSq eisenRatScaleQ; dsimp only; ring
theorem eisenRatOfInt_mul (a b : EisenInt) : eisenRatOfInt (a * b) = eisenRatOfInt a * eisenRatOfInt b := by ext <;> simp [eisenRatOfInt]
theorem eisenRatOfInt_normSq (z : EisenInt) : eisenRatNormSq (eisenRatOfInt z) = (eisenNormSq z : ℚ) := by unfold eisenRatNormSq eisenRatOfInt eisenNormSq; push_cast; ring
theorem eisenRatInv_mul {z : EisenRat} (hz : eisenRatNormSq z ≠ 0) : eisenRatInv z * z = 1 := by
  have hmul : eisenRatConj z * z = eisenRatScaleQ (eisenRatNormSq z) 1 := by ext <;> simp [eisenRatConj, eisenRatNormSq, eisenRatScaleQ] <;> ring
  unfold eisenRatInv; rw [← eisenRatScaleQ_mul_left, hmul]; ext <;> simp [eisenRatScaleQ, inv_mul_cancel₀ hz]

-- SECTION 2: HYBRID 2D 5UP SIGNATURES, `2D-C01`–`C05`, `|F_min| ≤ 2`, `2D-T9` & RECIPROCITY
def IsGaussBalancedDivisor (α d : GaussInt) : Prop := gaussInPrimaryQ1 d ∧ d ∣ α ∧ gaussNormSq d * gaussNormSq d ≤ gaussNormSq α
def IsGaussBalancedMaxPair (α d e : GaussInt) : Prop :=
  IsGaussBalancedDivisor α d ∧ (∀ d' : GaussInt, IsGaussBalancedDivisor α d' → gaussNormSq d' ≤ gaussNormSq d) ∧
  gaussInPrimaryQ1 e ∧ ∃ u : GaussInt, gaussNormSq u = 1 ∧ α = u * d * e
def IsEisenBalancedDivisor (α d : EisenInt) : Prop := eisenInPrimaryS6 d ∧ d ∣ α ∧ eisenNormSq d * eisenNormSq d ≤ eisenNormSq α
def IsEisenBalancedMaxPair (α d e : EisenInt) : Prop :=
  IsEisenBalancedDivisor α d ∧ (∀ d' : EisenInt, IsEisenBalancedDivisor α d' → eisenNormSq d' ≤ eisenNormSq d) ∧
  eisenInPrimaryS6 e ∧ ∃ u : EisenInt, eisenNormSq u = 1 ∧ α = u * d * e

structure GaussHybrid5UPSignature (α : GaussInt) where
  yUnit : GaussInt
  zUnit : GaussInt
  yInverse : GaussInt
  zInverse : GaussInt
  uUnitCarry : GaussInt
  bPulse : GaussInt → ℕ
  balancedMax : GaussInt → GaussInt → Prop
  h_unit_inv : yInverse = zUnit ∧ zInverse = yUnit
  h_lpf : IsGaussLPF yUnit α
  h_prod : α = uUnitCarry * yUnit * zUnit
  h_pulse : ∀ δ, bPulse δ = bPulseGauss δ α
  h_balanced : ∀ d e, balancedMax d e ↔ IsGaussBalancedMaxPair α d e

structure EisenHybrid5UPSignature (α : EisenInt) where
  yUnit : EisenInt
  zUnit : EisenInt
  yInverse : EisenInt
  zInverse : EisenInt
  uUnitCarry : EisenInt
  bPulse : EisenInt → ℕ
  balancedMax : EisenInt → EisenInt → Prop
  h_unit_inv : yInverse = zUnit ∧ zInverse = yUnit
  h_lpf : IsEisenLPF yUnit α
  h_prod : α = uUnitCarry * yUnit * zUnit
  h_pulse : ∀ δ, bPulse δ = bPulseEisen δ α
  h_balanced : ∀ d e, balancedMax d e ↔ IsEisenBalancedMaxPair α d e

private lemma gauss_mul_conj_local (z : GaussInt) : z * gaussConj z = ⟨gaussNormSq z, 0⟩ := by ext <;> [ (simp [gaussConj, gaussNormSq]); (simp [gaussConj]; ring) ]
private lemma eisen_mul_conj_local (z : EisenInt) : z * eisenConj z = ⟨eisenNormSq z, 0⟩ := by ext <;> [ (simp [eisenConj, eisenNormSq]; ring); (simp [eisenConj]; ring) ]
private lemma gauss_unit_eq_one_Q1 {u x y : GaussInt} (hx : gaussInPrimaryQ1 x) (hy : gaussInPrimaryQ1 y) (hu : gaussNormSq u = 1) (heq : x = u * y) : u = 1 := by
  rcases (gaussNormSq_eq_one_iff u).mp hu with rfl | rfl | rfl | rfl; · rfl
  all_goals (exfalso; have h1 := hx.1; have h2 := hx.2; rw [heq] at h1 h2; simp [gaussI] at h1 h2; linarith [hy.1, hy.2])
private lemma eisen_unit_eq_one_S6 {u x y : EisenInt} (hx : eisenInPrimaryS6 x) (hy : eisenInPrimaryS6 y) (hu : eisenNormSq u = 1) (heq : x = u * y) : u = 1 := by
  rcases (eisenNormSq_eq_one_iff u).mp hu with rfl | rfl | rfl | rfl | rfl | rfl; · rfl
  all_goals (exfalso; have h1 := hx.1; have h2 := hx.2; rw [heq] at h1 h2; simp [eisenZeta6] at h1 h2; linarith [hy.1, hy.2])

private lemma ring_c01_c05_aux {R : Type*} [CommRing R] [NoZeroDivisors R] (normSq : R → ℤ)
    (IsPrim IsPr : R → Prop) (IsLPF2 : R → R → Prop) (lexLE : R → R → Prop) (conjFn primU primP : R → R)
    (hns_mul : ∀ a b, normSq (a * b) = normSq a * normSq b) (hns_one : normSq 1 = 1) (hns_zero : normSq 0 = 0)
    (hns_pos : ∀ a, 0 < normSq a ↔ a ≠ 0) (hns_conj : ∀ a, normSq (conjFn a) = normSq a) (hmul_conj : ∀ u, normSq u = 1 → u * conjFn u = 1)
    (hdec : ∀ z, z ≠ 0 → normSq (primU z) = 1 ∧ IsPrim (primP z) ∧ primU z * primP z = z) (h1P : IsPrim 1)
    (hu1 : ∀ u x y, IsPrim x → IsPrim y → normSq u = 1 → x = u * y → u = 1) (hpr_eq : ∀ p q, IsPr p → IsPrim q → 2 ≤ normSq q → q ∣ p → q = p)
    (hlpf_pr : ∀ y α, IsLPF2 y α → IsPr y ∧ y ∣ α) (hpr_2 : ∀ p, IsPr p → 2 ≤ normSq p) (hpr_P : ∀ p, IsPr p → IsPrim p)
    (hcut : ∀ α yU cof, IsPrim α → 2 ≤ normSq α → ¬ IsPr α → IsLPF2 yU α → α = yU * cof → normSq yU * normSq yU ≤ normSq α ∧ ∀ π', IsLPF2 π' (primP cof) → lexLE yU π')
    {α yU zU u : R} (hαP : IsPrim α) (hα2 : 2 ≤ normSq α) (hlpf : IsLPF2 yU α) (hzP : IsPrim zU) (hu_ns : normSq u = 1) (hfac : α = u * yU * zU) :
    (IsPr α ↔ zU = 1) ∧ (¬ IsPr α → normSq yU * normSq yU ≤ normSq α ∧ 2 ≤ normSq zU ∧ ∀ π', IsLPF2 π' zU → lexLE yU π') := by
  have hz_ne : zU ≠ 0 := fun h0 => by rw [h0, mul_zero] at hfac; rw [hfac, hns_zero] at hα2; linarith
  have hz1_pos := (hns_pos zU).mpr hz_ne
  have hp_iff : IsPr α ↔ zU = 1 := ⟨fun hpr => by
    have heq := hpr_eq α yU hpr (hpr_P _ (hlpf_pr _ _ hlpf).1) (hpr_2 _ (hlpf_pr _ _ hlpf).1) (hlpf_pr _ _ hlpf).2
    have huc : u * zU = 1 := sub_eq_zero.mp ((eq_zero_or_eq_zero_of_mul_eq_zero (by rw [mul_sub, show yU * (u * zU) = yU * 1 by rw [← mul_assoc, mul_comm yU u, ← hfac, ← heq, mul_one], sub_self])).resolve_left ((hns_pos yU).mp (by linarith [hpr_2 yU (hlpf_pr _ _ hlpf).1])))
    exact (hu1 zU zU 1 hzP h1P (by have h := congrArg normSq huc; rw [hns_mul, hu_ns, one_mul] at h; linarith [hns_one]) (mul_one zU).symm),
    fun h1 => by subst h1; rw [mul_one] at hfac; rw [hu1 u α yU hαP (hpr_P _ (hlpf_pr _ _ hlpf).1) hu_ns hfac, one_mul] at hfac; exact hfac ▸ (hlpf_pr _ _ hlpf).1⟩
  refine ⟨hp_iff, fun hnp => ?_⟩
  have hz2 : 2 ≤ normSq zU := by by_contra hlt; exact hnp (hp_iff.mpr (hu1 zU zU 1 hzP h1P (by linarith) (mul_one zU).symm))
  obtain ⟨hsq, hcut'⟩ := hcut α yU (u * zU) hαP hα2 hnp hlpf (by rw [hfac]; ring)
  have hpart : primP (u * zU) = zU := by
    have hd := hdec (u * zU) (mul_ne_zero ((hns_pos u).mp (by linarith)) hz_ne)
    have heq : zU = (conjFn u * primU (u * zU)) * primP (u * zU) := by
      calc zU = (conjFn u * u) * zU := by rw [mul_comm (conjFn u), hmul_conj u hu_ns, one_mul]
        _ = conjFn u * (u * zU) := by ring
        _ = conjFn u * (primU (u * zU) * primP (u * zU)) := by rw [hd.2.2]
        _ = _ := by ring
    rw [hu1 (conjFn u * primU (u * zU)) zU (primP (u * zU)) hzP hd.2.1 (by rw [hns_mul, hns_conj, hu_ns, hd.1, mul_one]) heq, one_mul] at heq; exact heq.symm
  exact ⟨hsq, hz2, fun π' hπ' => hcut' π' (hpart.symm ▸ hπ')⟩

/-- **`2D-C01`–`C05` (Gaussian & Eisenstein Prime-Free Detection + Inverse Truncation):** -/
theorem dual2D_c01_c05_primeFree_and_inverseTruncation :
    (∀ α : GaussInt, gaussInPrimaryQ1 α → 2 ≤ gaussNormSq α →
      ((∃ δ : GaussInt, gaussInPrimaryQ1 δ ∧ 2 ≤ gaussNormSq δ ∧ gaussNormSq δ * gaussNormSq δ ≤ gaussNormSq α ∧ bPulseGauss δ α = 1) ↔ ¬ isGaussPrimaryPrime α) ∧
      (∀ yU zU u : GaussInt, IsGaussLPF yU α → gaussInPrimaryQ1 zU → gaussNormSq u = 1 → α = u * yU * zU →
        (isGaussPrimaryPrime α ↔ zU = 1) ∧ (¬ isGaussPrimaryPrime α → gaussNormSq yU * gaussNormSq yU ≤ gaussNormSq α ∧ 2 ≤ gaussNormSq zU ∧ ∀ π' : GaussInt, IsGaussLPF π' zU → gaussLexLE yU π'))) ∧
    (∀ α : EisenInt, eisenInPrimaryS6 α → 2 ≤ eisenNormSq α →
      ((∃ δ : EisenInt, eisenInPrimaryS6 δ ∧ 2 ≤ eisenNormSq δ ∧ eisenNormSq δ * eisenNormSq δ ≤ eisenNormSq α ∧ bPulseEisen δ α = 1) ↔ ¬ isEisenPrimaryPrime α) ∧
      (∀ yU zU u : EisenInt, IsEisenLPF yU α → eisenInPrimaryS6 zU → eisenNormSq u = 1 → α = u * yU * zU →
        (isEisenPrimaryPrime α ↔ zU = 1) ∧ (¬ isEisenPrimaryPrime α → eisenNormSq yU * eisenNormSq yU ≤ eisenNormSq α ∧ 2 ≤ eisenNormSq zU ∧ ∀ π' : EisenInt, IsEisenLPF π' zU → eisenLexLE yU π'))) :=
  ⟨fun α hαQ hα2 => ⟨by rw [gaussPrime_iff_squareCutoff hαQ hα2]; push Not; exact ⟨fun ⟨δ, hQ, h2, hsq, hb⟩ => ⟨δ, hQ, h2, hsq, (bPulseGauss_eq_one_iff_dvd ((gaussNormSq_pos_iff δ).mp (by linarith))).mp hb⟩, fun ⟨δ, hQ, h2, hsq, hd⟩ => ⟨δ, hQ, h2, hsq, (bPulseGauss_eq_one_iff_dvd ((gaussNormSq_pos_iff δ).mp (by linarith))).mpr hd⟩⟩,
    fun yU zU u hlpf hzQ hu hfac => ring_c01_c05_aux gaussNormSq gaussInPrimaryQ1 isGaussPrimaryPrime IsGaussLPF gaussLexLE gaussConj gaussPrimaryUnit gaussPrimaryPart
      gaussNormSq_mul (by simp [gaussNormSq]) (by simp [gaussNormSq]) gaussNormSq_pos_iff (fun _ => by unfold gaussNormSq gaussConj; ring) (fun _ hu => by rw [gauss_mul_conj_local, hu]; rfl) (fun _ hz => gaussPrimaryDecompose hz)
      ⟨by norm_num, by norm_num⟩ (fun _ _ _ => gauss_unit_eq_one_Q1) (fun _ _ hp hq h2 hd => hp.2.2 _ hq h2 hd) (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ h => h.2.1) (fun _ h => h.1) (fun _ _ _ hQ h2 hnp hl hf => gaussLPF_square_cutoff hQ h2 hnp hl hf) hαQ hα2 hlpf hzQ hu hfac⟩,
   fun α hαS hα2 => ⟨by rw [eisenPrime_iff_squareCutoff hαS hα2]; push Not; exact ⟨fun ⟨δ, hS, h2, hsq, hb⟩ => ⟨δ, hS, h2, hsq, (bPulseEisen_eq_one_iff_dvd ((eisenNormSq_pos_iff δ).mp (by linarith))).mp hb⟩, fun ⟨δ, hS, h2, hsq, hd⟩ => ⟨δ, hS, h2, hsq, (bPulseEisen_eq_one_iff_dvd ((eisenNormSq_pos_iff δ).mp (by linarith))).mpr hd⟩⟩,
    fun yU zU u hlpf hzQ hu hfac => ring_c01_c05_aux eisenNormSq eisenInPrimaryS6 isEisenPrimaryPrime IsEisenLPF eisenLexLE eisenConj eisenPrimaryUnit eisenPrimaryPart
      eisenNormSq_mul (by simp [eisenNormSq]) (by simp [eisenNormSq]) eisenNormSq_pos_iff (fun _ => by unfold eisenNormSq eisenConj; ring) (fun _ hu => by rw [eisen_mul_conj_local, hu]; rfl) (fun _ hz => eisenPrimaryDecompose hz)
      ⟨by norm_num, by norm_num⟩ (fun _ _ _ => eisen_unit_eq_one_S6) (fun _ _ hp hq h2 hd => hp.2.2 _ hq h2 hd) (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ h => h.2.1) (fun _ h => h.1) (fun _ _ _ hS h2 hnp hl hf => eisenLPF_square_cutoff hS h2 hnp hl hf) hαS hα2 hlpf hzQ hu hfac⟩⟩

private lemma ring_minimalOwnerFiber_aux {R : Type*} [CommRing R] (normSq : R → ℤ) (IsPrim IsPr : R → Prop)
    (conjFn primU primP normConjFn : R → R) (hnc_def : ∀ z, normConjFn z = primP (conjFn z))
    (hns_mul : ∀ a b, normSq (a * b) = normSq a * normSq b) (hns_zero : normSq 0 = 0) (hns_pos : ∀ a, 0 < normSq a ↔ a ≠ 0)
    (hns_conj : ∀ a, normSq (conjFn a) = normSq a) (hmul_conj_eq : ∀ a b, normSq a = normSq b → b ∣ a * conjFn a)
    (hmul_u : ∀ u, normSq u = 1 → u * conjFn u = 1) (hdec : ∀ z, z ≠ 0 → normSq (primU z) = 1 ∧ IsPrim (primP z) ∧ primU z * primP z = z)
    (hu1 : ∀ u x y, IsPrim x → IsPrim y → normSq u = 1 → x = u * y → u = 1) (hdvd_mul : ∀ q a b, IsPr q → q ∣ a * b → q ∣ a ∨ q ∣ b)
    (hpr2 : ∀ q, IsPr q → 2 ≤ normSq q) (hpr_P : ∀ q, IsPr q → IsPrim q) (hpr_eq : ∀ p q, IsPr p → IsPrim q → 2 ≤ normSq q → q ∣ p → q = p)
    {π₀ π : R} (h₀ : IsPr π₀) (hπ : IsPr π) (hns : normSq π = normSq π₀) : π = π₀ ∨ π = normConjFn π₀ := by
  rcases hdvd_mul π π₀ (conjFn π₀) hπ (hmul_conj_eq π₀ π hns.symm) with h1 | ⟨k, hk⟩
  · exact Or.inl (hpr_eq π₀ π h₀ (hpr_P π hπ) (hpr2 π hπ) h1)
  · right; have hc0 : conjFn π₀ ≠ 0 := fun hc => by have := congrArg normSq hc; rw [hns_conj, hns_zero] at this; linarith [hpr2 π₀ h₀]
    have hd := hdec (conjFn π₀) hc0
    obtain ⟨m, hm⟩ : π ∣ normConjFn π₀ := ⟨conjFn (primU (conjFn π₀)) * k, by
      calc normConjFn π₀ = primP (conjFn π₀) := hnc_def π₀
        _ = (conjFn (primU (conjFn π₀)) * primU (conjFn π₀)) * primP (conjFn π₀) := by rw [mul_comm (conjFn _), hmul_u _ hd.1, one_mul]
        _ = conjFn (primU (conjFn π₀)) * (primU (conjFn π₀) * primP (conjFn π₀)) := by ring
        _ = conjFn (primU (conjFn π₀)) * (π * k) := by rw [hd.2.2, hk]
        _ = π * (conjFn (primU (conjFn π₀)) * k) := by ring⟩
    have hnc_ns : normSq (normConjFn π₀) = normSq π₀ := by rw [hnc_def]; have h := congrArg normSq hd.2.2; rw [hns_mul, hd.1, one_mul] at h; exact h.trans (hns_conj π₀)
    have hm_ns1 : normSq m = 1 := by
      have hmul := congrArg normSq hm; rw [hns_mul, hnc_ns, ← hns] at hmul
      have hm0 : m ≠ 0 := fun h0 => by rw [h0, mul_zero] at hm; have h := congrArg normSq hm; rw [hns_zero, hnc_ns] at h; linarith [hpr2 π₀ h₀]
      have := (hns_pos m).mpr hm0; nlinarith [hpr2 π hπ]
    rw [hm, hu1 m (normConjFn π₀) π ((hnc_def π₀).symm ▸ hd.2.1) (hpr_P π hπ) hm_ns1 (hm.trans (mul_comm π m)), mul_one]

/-- **`|F_min| ≤ 2` Minimal-Owner Fiber Cap (Gaussian `ℤ[i]` & Eisenstein `ℤ[ω]`):** -/
theorem minimalOwnerFiber_card_le_two :
    (∀ π₀ π : GaussInt, isGaussPrimaryPrime π₀ → isGaussPrimaryPrime π → gaussNormSq π = gaussNormSq π₀ → π = π₀ ∨ π = gaussNormConj π₀) ∧
    (∀ π₀ π : EisenInt, isEisenPrimaryPrime π₀ → isEisenPrimaryPrime π → eisenNormSq π = eisenNormSq π₀ → π = π₀ ∨ π = eisenNormConj π₀) :=
  ⟨fun π₀ π h₀ hπ hns => ring_minimalOwnerFiber_aux gaussNormSq gaussInPrimaryQ1 isGaussPrimaryPrime gaussConj gaussPrimaryUnit gaussPrimaryPart
      gaussNormConj (fun _ => rfl) gaussNormSq_mul (by simp [gaussNormSq]) gaussNormSq_pos_iff (fun _ => by unfold gaussNormSq gaussConj; ring)
      (fun a b hab => by rw [gauss_mul_conj_local, hab, ← gauss_mul_conj_local]; exact dvd_mul_right b _) (fun _ hu => by rw [gauss_mul_conj_local, hu]; rfl)
      (fun _ hz => gaussPrimaryDecompose hz) (fun _ _ _ => gauss_unit_eq_one_Q1) (fun _ _ _ => isGaussPrimaryPrime_dvd_mul) (fun _ h => h.2.1) (fun _ h => h.1) (fun _ _ hp hq h2 hd => hp.2.2 _ hq h2 hd) h₀ hπ hns,
   fun π₀ π h₀ hπ hns => ring_minimalOwnerFiber_aux eisenNormSq eisenInPrimaryS6 isEisenPrimaryPrime eisenConj eisenPrimaryUnit eisenPrimaryPart
      eisenNormConj (fun _ => rfl) eisenNormSq_mul (by simp [eisenNormSq]) eisenNormSq_pos_iff (fun _ => by unfold eisenNormSq eisenConj; ring)
      (fun a b hab => by rw [eisen_mul_conj_local, hab, ← eisen_mul_conj_local]; exact dvd_mul_right b _) (fun _ hu => by rw [eisen_mul_conj_local, hu]; rfl)
      (fun _ hz => eisenPrimaryDecompose hz) (fun _ _ _ => eisen_unit_eq_one_S6) (fun _ _ _ => isEisenPrimaryPrime_dvd_mul) (fun _ h => h.2.1) (fun _ h => h.1) (fun _ _ hp hq h2 hd => hp.2.2 _ hq h2 hd) h₀ hπ hns⟩

private lemma ring_dvd_of_dvd_pow {R : Type*} [CommRing R] (normSq : R → ℤ) (hns_mul : ∀ a b : R, normSq (a * b) = normSq a * normSq b)
    (hns_one : normSq 1 = 1) (IsPr : R → Prop) (hpr2 : ∀ q, IsPr q → 2 ≤ normSq q) (hdvd_mul : ∀ q a b, IsPr q → q ∣ a * b → q ∣ a ∨ q ∣ b)
    {q π : R} (hq : IsPr q) : ∀ m : ℕ, q ∣ π ^ m → q ∣ π
  | 0, ⟨c, hc⟩ => by exfalso; have h := congrArg normSq hc; rw [pow_zero, hns_one, hns_mul] at h; linarith [hpr2 q hq, Int.le_of_dvd one_pos ⟨normSq c, h⟩]
  | m + 1, hd => by rw [pow_succ] at hd; exact (hdvd_mul q _ _ hq hd).elim (ring_dvd_of_dvd_pow normSq hns_mul hns_one IsPr hpr2 hdvd_mul hq m) id

private lemma ring_dvd_prime_pow_cls {R : Type*} [CommRing R] [NoZeroDivisors R] (normSq : R → ℤ)
    (hns_mul : ∀ a b : R, normSq (a * b) = normSq a * normSq b) (hns_nn : ∀ a : R, 0 ≤ normSq a) (hns_one : normSq 1 = 1) (hns_zero : normSq 0 = 0)
    (hns_pos : ∀ a : R, 0 < normSq a ↔ a ≠ 0) (IsPr : R → Prop) (hpr2 : ∀ q, IsPr q → 2 ≤ normSq q)
    (hdvd_mul : ∀ q a b, IsPr q → q ∣ a * b → q ∣ a ∨ q ∣ b) (hpr_eq : ∀ p q, IsPr p → IsPr q → q ∣ p → q = p)
    (hex : ∀ d : R, 2 ≤ normSq d → ∃ q, IsPr q ∧ q ∣ d) {π : R} (hπ : IsPr π) :
    ∀ (k : ℕ) (d : R), d ∣ π ^ k → ∃ j ≤ k, ∃ u : R, normSq u = 1 ∧ d = u * π ^ j := by
  intro k; induction k with
  | zero => intro d ⟨c, hc⟩; have hd0 : d ≠ 0 := fun h0 => by rw [h0, zero_mul] at hc; have h := congrArg normSq hc; rw [pow_zero, hns_one, hns_zero] at h; linarith
            exact ⟨0, le_rfl, d, by
              have h := congrArg normSq hc; rw [pow_zero, hns_one, hns_mul] at h
              have hd_pos : 0 < normSq d := (hns_pos d).mpr hd0
              have hc_nn := hns_nn c
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · linarith [Int.add_one_le_of_lt hd_pos]
              · have h2 : 2 ≤ normSq d := Int.add_one_le_of_lt hgt
                by_cases hc0 : normSq c = 0
                · rw [hc0, mul_zero] at h; norm_num at h
                · have hc1 : 1 ≤ normSq c := Int.add_one_le_of_lt (lt_of_le_of_ne hc_nn (Ne.symm hc0))
                  nlinarith, by rw [pow_zero, mul_one]⟩
  | succ k ih => intro d hd; have hπ_ne := (hns_pos π).mp (by linarith [hpr2 π hπ]); have hd0 : d ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hd; exact pow_ne_zero (k + 1) hπ_ne hd
                 by_cases hd1 : normSq d = 1; · exact ⟨0, Nat.zero_le _, d, hd1, by rw [pow_zero, mul_one]⟩
                 · obtain ⟨q, hq, hqd⟩ := hex d (by have hp := (hns_pos d).mpr hd0; by_contra hlt; exact hd1 (by linarith))
                   have hq_eq : q = π := hpr_eq π q hπ hq (ring_dvd_of_dvd_pow normSq hns_mul hns_one IsPr hpr2 hdvd_mul hq (k + 1) (dvd_trans hqd hd))
                   subst hq_eq; rcases hqd with ⟨d', rfl⟩
                   obtain ⟨j, hj, u, hu, rfl⟩ := ih d' (by rcases hd with ⟨c, hc⟩; exact ⟨c, sub_eq_zero.mp ((eq_zero_or_eq_zero_of_mul_eq_zero (by rw [mul_sub, ← mul_assoc, ← pow_succ', ← hc]; ring)).resolve_left hπ_ne)⟩)
                   exact ⟨j + 1, Nat.succ_le_succ hj, u, hu, by rw [pow_succ']; ring⟩

private lemma ring_t9_ladder_aux {R : Type*} [CommRing R] [NoZeroDivisors R] (normSq : R → ℤ) (IsPrim IsPr : R → Prop)
    (conjFn primU primP : R → R) (hns_mul : ∀ a b, normSq (a * b) = normSq a * normSq b) (hns_nn : ∀ a, 0 ≤ normSq a)
    (hns_one : normSq 1 = 1) (hns_zero : normSq 0 = 0) (hns_pos : ∀ a, 0 < normSq a ↔ a ≠ 0) (hmul_u : ∀ u, normSq u = 1 → u * conjFn u = 1)
    (hdec : ∀ z, z ≠ 0 → normSq (primU z) = 1 ∧ IsPrim (primP z) ∧ primU z * primP z = z) (hpr2 : ∀ q, IsPr q → 2 ≤ normSq q)
    (hdvd_mul : ∀ q a b, IsPr q → q ∣ a * b → q ∣ a ∨ q ∣ b) (hpr_eq : ∀ p q, IsPr p → IsPr q → q ∣ p → q = p)
    (hex : ∀ d : R, 2 ≤ normSq d → ∃ q, IsPr q ∧ q ∣ d) {π u : R} (hπ : IsPr π) (hu : normSq u = 1) (k : ℕ) :
    let d := primP (π ^ (k / 2)); let e := primP (π ^ ((k + 1) / 2))
    (IsPrim d ∧ d ∣ u * π ^ k ∧ normSq d * normSq d ≤ normSq (u * π ^ k)) ∧
    (∀ d', IsPrim d' ∧ d' ∣ u * π ^ k ∧ normSq d' * normSq d' ≤ normSq (u * π ^ k) → normSq d' ≤ normSq d) ∧
    IsPrim e ∧ ∃ u', normSq u' = 1 ∧ u * π ^ k = u' * d * e := by
  have hsum : k / 2 + (k + 1) / 2 = k := by
    have hm := Nat.div_add_mod k 2; rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · rw [h0, add_zero] at hm; have hdiv : (k + 1) / 2 = k / 2 := by rw [← hm, add_comm, Nat.add_mul_div_left 1 (k / 2) (by norm_num)]; norm_num
      linarith
    · rw [h1] at hm; have hdiv : (k + 1) / 2 = k / 2 + 1 := by rw [show k + 1 = 2 * (k / 2 + 1) by linarith, Nat.mul_div_right _ (by norm_num)]
      linarith
  have hπ_ne := (hns_pos π).mp (by linarith [hpr2 π hπ])
  have hd1 := hdec (π ^ (k / 2)) (pow_ne_zero (k / 2) hπ_ne); have hd2 := hdec (π ^ ((k + 1) / 2)) (pow_ne_zero ((k + 1) / 2) hπ_ne)
  have hns_pow : ∀ (z : R) (m : ℕ), normSq (z ^ m) = normSq z ^ m := fun z m => by induction m with | zero => rw [pow_zero, pow_zero, hns_one] | succ j ih => rw [pow_succ, hns_mul, ih, pow_succ]
  have hns_d1 : normSq (primP (π ^ (k / 2))) = normSq π ^ (k / 2) := by have h := congrArg normSq hd1.2.2; rw [hns_mul, hd1.1, one_mul, hns_pow] at h; exact h
  have hns_α : normSq (u * π ^ k) = normSq π ^ k := by rw [hns_mul, hu, one_mul, hns_pow]
  have hfac_eq : u * π ^ k = (u * primU (π ^ (k / 2)) * primU (π ^ ((k + 1) / 2))) * primP (π ^ (k / 2)) * primP (π ^ ((k + 1) / 2)) := by
    calc u * π ^ k = u * (π ^ (k / 2) * π ^ ((k + 1) / 2)) := by rw [← pow_add, hsum]
      _ = u * ((primU (π ^ (k / 2)) * primP (π ^ (k / 2))) * (primU (π ^ ((k + 1) / 2)) * primP (π ^ ((k + 1) / 2)))) := by rw [hd1.2.2, hd2.2.2]
      _ = _ := by ring
  refine ⟨⟨hd1.2.1, ⟨(u * primU (π ^ (k / 2)) * primU (π ^ ((k + 1) / 2))) * primP (π ^ ((k + 1) / 2)), by rw [hfac_eq]; ring⟩,
    by rw [hns_d1, hns_α, ← pow_add, ← two_mul]; exact pow_le_pow_right₀ (by linarith [hpr2 π hπ]) (Nat.mul_div_le k 2)⟩, fun d' ⟨_, hd', hd'sq⟩ => ?_,
    hd2.2.1, _, by rw [hns_mul, hns_mul, hu, hd1.1, hd2.1, one_mul, one_mul], hfac_eq⟩
  have hd'_pow : d' ∣ π ^ k := by
    rcases hd' with ⟨c, hc⟩
    exact ⟨conjFn u * c, by
      calc π ^ k = (conjFn u * u) * π ^ k := by rw [mul_comm (conjFn u), hmul_u u hu, one_mul]
        _ = conjFn u * (u * π ^ k) := by ring
        _ = conjFn u * (d' * c) := by rw [hc]
        _ = d' * (conjFn u * c) := by ring⟩
  obtain ⟨j, _, w, hw, rfl⟩ := ring_dvd_prime_pow_cls normSq hns_mul hns_nn hns_one hns_zero hns_pos IsPr hpr2 hdvd_mul hpr_eq hex hπ k d' hd'_pow
  have hns_d' : normSq (w * π ^ j) = normSq π ^ j := by rw [hns_mul, hw, one_mul, hns_pow]
  rw [hns_d', hns_α, ← pow_add, ← two_mul] at hd'sq
  set N := (normSq π).toNat; have hN_eq : (N : ℤ) = normSq π := Int.toNat_of_nonneg (by linarith [hpr2 π hπ])
  have hN2 : 2 ≤ N := Int.ofNat_le.mp (by rw [hN_eq]; exact hpr2 π hπ)
  have h2j_le : 2 * j ≤ k := (Nat.pow_le_pow_iff_right (by linarith : 1 < N)).mp (by rw [← Int.ofNat_le, Nat.cast_pow, Nat.cast_pow, hN_eq]; exact hd'sq)
  rw [hns_d', hns_d1]; exact pow_le_pow_right₀ (by linarith [hpr2 π hπ]) ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith))

/-- **`2D-T9` (Gaussian & Eisenstein Prime-Power Balanced Ladder):** -/
theorem dual2D_t9_primePower_ladder :
    (∀ (π u : GaussInt) (k : ℕ), isGaussPrimaryPrime π → gaussNormSq u = 1 → 1 ≤ k → IsGaussBalancedMaxPair (u * π ^ k) (gaussPrimaryPart (π ^ (k / 2))) (gaussPrimaryPart (π ^ ((k + 1) / 2)))) ∧
    (∀ (π u : EisenInt) (k : ℕ), isEisenPrimaryPrime π → eisenNormSq u = 1 → 1 ≤ k → IsEisenBalancedMaxPair (u * π ^ k) (eisenPrimaryPart (π ^ (k / 2))) (eisenPrimaryPart (π ^ ((k + 1) / 2)))) :=
  ⟨fun π u k hπ hu _ => ring_t9_ladder_aux gaussNormSq gaussInPrimaryQ1 isGaussPrimaryPrime gaussConj gaussPrimaryUnit gaussPrimaryPart
      gaussNormSq_mul gaussNormSq_nonneg (by simp [gaussNormSq]) (by simp [gaussNormSq]) gaussNormSq_pos_iff (fun _ h => by rw [gauss_mul_conj_local, h]; rfl)
      (fun _ hz => gaussPrimaryDecompose hz) (fun _ h => h.2.1) (fun _ _ _ => isGaussPrimaryPrime_dvd_mul)
      (fun _ _ hp hq hd => hp.2.2 _ hq.1 hq.2.1 hd) (fun d hd => let ⟨q, hq, hqd, _⟩ := exists_gaussPrimaryPrime_dvd hd; ⟨q, hq, hqd⟩) hπ hu k,
   fun π u k hπ hu _ => ring_t9_ladder_aux eisenNormSq eisenInPrimaryS6 isEisenPrimaryPrime eisenConj eisenPrimaryUnit eisenPrimaryPart
      eisenNormSq_mul eisenNormSq_nonneg (by simp [eisenNormSq]) (by simp [eisenNormSq]) eisenNormSq_pos_iff (fun _ h => by rw [eisen_mul_conj_local, h]; rfl)
      (fun _ hz => eisenPrimaryDecompose hz) (fun _ h => h.2.1) (fun _ _ _ => isEisenPrimaryPrime_dvd_mul)
      (fun _ _ hp hq hd => hp.2.2 _ hq.1 hq.2.1 hd) (fun d hd2 => by
        obtain ⟨ps, hps⟩ := exists_isEisenPrimeList _ d rfl (by linarith); rcases ps with _ | ⟨q, rest⟩
        · exfalso; obtain ⟨_, u0, hu0, hde⟩ := hps; rw [List.prod_nil, mul_one] at hde; rw [hde, hu0] at hd2; linarith
        · obtain ⟨hpr_all, u0, hu0, hde⟩ := hps; exact ⟨q, hpr_all q List.mem_cons_self, ⟨u0 * rest.prod, by rw [hde, List.prod_cons]; ring⟩⟩) hπ hu k⟩

/-- **1-Bit Binary Chiral Carry Law (`u ∈ {1, -i}` on `Q₁` and `u ∈ {1, -ω}` on `S₆`).** -/
theorem dual2D_oneBit_chiral_carries :
    (∀ a b : GaussInt, gaussInPrimaryQ1 a → gaussInPrimaryQ1 b → ∃ u : GaussInt, (u = 1 ∨ u = -gaussI) ∧
      gaussPrimaryPart (a * b) = u * (a * b) ∧ (gaussPrimaryUnit (a * b) = 1 ∨ gaussPrimaryUnit (a * b) = gaussI)) ∧
    (∀ a b : EisenInt, eisenInPrimaryS6 a → eisenInPrimaryS6 b → ∃ u : EisenInt, (u = 1 ∨ u = -eisenOmega) ∧
      eisenPrimaryPart (a * b) = u * (a * b) ∧ (eisenPrimaryUnit (a * b) = 1 ∨ eisenPrimaryUnit (a * b) = eisenZeta6)) := by
  refine ⟨fun a b ha hb => ?_, fun a b ha hb => ?_⟩
  · by_cases hle : a.re * b.re ≤ a.im * b.im
    · have hu := (gaussPrimaryUnit_mul_Q1_iff ha hb).1.mpr hle; refine ⟨-gaussI, Or.inr rfl, ?_, Or.inr hu⟩; unfold gaussPrimaryPart; rw [hu, show gaussConj gaussI = -gaussI by ext <;> simp [gaussConj, gaussI]]
    · have hu := (gaussPrimaryUnit_mul_Q1_iff ha hb).2.mpr (lt_of_not_ge hle); refine ⟨1, Or.inl rfl, ?_, Or.inl hu⟩; unfold gaussPrimaryPart; rw [hu, show gaussConj (1 : GaussInt) = 1 by ext <;> simp [gaussConj]]
  · by_cases hle : a.re * b.re ≤ a.re * b.om + a.om * b.re
    · have hu := (eisenPrimaryUnit_mul_S6_iff ha hb).1.mpr hle; refine ⟨-eisenOmega, Or.inr rfl, ?_, Or.inr hu⟩; unfold eisenPrimaryPart; rw [hu, show eisenConj eisenZeta6 = -eisenOmega by ext <;> simp [eisenConj, eisenZeta6, eisenOmega]]
    · have hu := (eisenPrimaryUnit_mul_S6_iff ha hb).2.mpr (lt_of_not_ge hle); refine ⟨1, Or.inl rfl, ?_, Or.inl hu⟩; unfold eisenPrimaryPart; rw [hu, show eisenConj (1 : EisenInt) = 1 by ext <;> simp [eisenConj]]

def gaussAngularRecip (k : ℕ) (z : GaussRat) : GaussRat := z ^ (4 * k) * gaussRatScaleQ (((gaussRatNormSq z) ^ (2 * k))⁻¹) 1
def gaussAngularRecipInt (k : ℕ) (z : GaussInt) : GaussRat := gaussAngularRecip k (gaussRatOfInt z)
def eisenAngularRecip (k : ℕ) (z : EisenRat) : EisenRat := z ^ (6 * k) * eisenRatScaleQ (((eisenRatNormSq z) ^ (3 * k))⁻¹) 1
def eisenAngularRecipInt (k : ℕ) (z : EisenInt) : EisenRat := eisenAngularRecip k (eisenRatOfInt z)

private lemma ring_angularRecip_aux {R : Type*} [CommRing R] (normSq : R → ℚ) (scaleQ : ℚ → R → R) (hns_mul : ∀ a b, normSq (a * b) = normSq a * normSq b) (hns_one : normSq 1 = 1)
    (hns_sc : ∀ q z, normSq (scaleQ q z) = q ^ 2 * normSq z) (hsc_mul : ∀ q r a b, scaleQ q a * scaleQ r b = scaleQ (q * r) (a * b)) (m : ℕ) :
    (∀ z : R, normSq z ≠ 0 → normSq (z ^ (2 * m) * scaleQ ((normSq z ^ m)⁻¹) 1) = 1) ∧
    (∀ a b : R, (a * b) ^ (2 * m) * scaleQ ((normSq (a * b) ^ m)⁻¹) 1 = (a ^ (2 * m) * scaleQ ((normSq a ^ m)⁻¹) 1) * (b ^ (2 * m) * scaleQ ((normSq b ^ m)⁻¹) 1)) := by
  have hpow : ∀ (n : ℕ) (w : R), normSq (w ^ n) = normSq w ^ n := fun n w => by induction n with | zero => rw [pow_zero, pow_zero, hns_one] | succ j ih => rw [pow_succ, hns_mul, ih, pow_succ]
  refine ⟨fun z hz => by rw [hns_mul, hpow, hns_sc, hns_one, mul_one, ← rat_inv_pow, ← pow_mul, mul_comm m 2, mul_inv_cancel₀ (pow_ne_zero (2 * m) hz)],
    fun a b => by rw [mul_pow, hns_mul, mul_pow, rat_mul_inv, show scaleQ ((normSq a ^ m)⁻¹ * (normSq b ^ m)⁻¹) 1 = scaleQ (normSq a ^ m)⁻¹ 1 * scaleQ (normSq b ^ m)⁻¹ 1 by rw [hsc_mul, mul_one]]; ring⟩

theorem gaussAngularRecip_normSq_and_unit_invariant (k : ℕ) :
    (∀ z : GaussRat, gaussRatNormSq z ≠ 0 → gaussRatNormSq (gaussAngularRecip k z) = 1) ∧ (∀ z : GaussInt, z ≠ 0 → gaussRatNormSq (gaussAngularRecipInt k z) = 1) ∧
    (∀ a b : GaussRat, gaussAngularRecip k (a * b) = gaussAngularRecip k a * gaussAngularRecip k b) ∧
    (∀ u : GaussInt, gaussNormSq u = 1 → gaussAngularRecipInt k u = 1 ∧ ∀ z : GaussRat, gaussAngularRecip k (gaussRatOfInt u * z) = gaussAngularRecip k z) := by
  have hx := ring_angularRecip_aux gaussRatNormSq gaussRatScaleQ gaussRatNormSq_mul (by simp [gaussRatNormSq]) gaussRatNormSq_scaleQ gaussRatScaleQ_mul_scale (2 * k)
  have hnorm : ∀ z, gaussRatNormSq z ≠ 0 → gaussRatNormSq (gaussAngularRecip k z) = 1 := fun z hz => by unfold gaussAngularRecip; rw [show 4 * k = 2 * (2 * k) by ring]; exact hx.1 z hz
  have hmul : ∀ a b, gaussAngularRecip k (a * b) = gaussAngularRecip k a * gaussAngularRecip k b := fun a b => by unfold gaussAngularRecip; rw [show 4 * k = 2 * (2 * k) by ring]; exact hx.2 a b
  have hu1 : ∀ u : GaussInt, gaussNormSq u = 1 → gaussAngularRecipInt k u = 1 := fun u hu => by
    unfold gaussAngularRecipInt gaussAngularRecip; rw [gaussRatOfInt_normSq, hu, Int.cast_one, one_pow, inv_one]
    have h4 : ∀ x : GaussRat, x ^ 4 = x * x * x * x := fun _ => by ring
    have hu4 : gaussRatOfInt u ^ 4 = 1 := by rcases (gaussNormSq_eq_one_iff u).mp hu with rfl | rfl | rfl | rfl <;> (rw [h4]; ext <;> simp [gaussRatOfInt, gaussI])
    rw [pow_mul, hu4, one_pow, one_mul]; ext <;> simp [gaussRatScaleQ]
  exact ⟨hnorm, fun z hz => hnorm _ (by rw [gaussRatOfInt_normSq]; exact Int.cast_ne_zero.mpr ((gaussNormSq_pos_iff z).mpr hz).ne'),
    hmul, fun u hu => ⟨hu1 u hu, fun z => by rw [hmul]; exact (congrArg (· * gaussAngularRecip k z) (hu1 u hu)).trans (one_mul _)⟩⟩

theorem eisenAngularRecip_normSq_and_unit_invariant (k : ℕ) :
    (∀ z : EisenRat, eisenRatNormSq z ≠ 0 → eisenRatNormSq (eisenAngularRecip k z) = 1) ∧ (∀ z : EisenInt, z ≠ 0 → eisenRatNormSq (eisenAngularRecipInt k z) = 1) ∧
    (∀ a b : EisenRat, eisenAngularRecip k (a * b) = eisenAngularRecip k a * eisenAngularRecip k b) ∧
    (∀ u : EisenInt, eisenNormSq u = 1 → eisenAngularRecipInt k u = 1 ∧ ∀ z : EisenRat, eisenAngularRecip k (eisenRatOfInt u * z) = eisenAngularRecip k z) := by
  have hx := ring_angularRecip_aux eisenRatNormSq eisenRatScaleQ eisenRatNormSq_mul (by simp [eisenRatNormSq]) eisenRatNormSq_scaleQ eisenRatScaleQ_mul_scale (3 * k)
  have hnorm : ∀ z, eisenRatNormSq z ≠ 0 → eisenRatNormSq (eisenAngularRecip k z) = 1 := fun z hz => by unfold eisenAngularRecip; rw [show 6 * k = 2 * (3 * k) by ring]; exact hx.1 z hz
  have hmul : ∀ a b, eisenAngularRecip k (a * b) = eisenAngularRecip k a * eisenAngularRecip k b := fun a b => by unfold eisenAngularRecip; rw [show 6 * k = 2 * (3 * k) by ring]; exact hx.2 a b
  have hu1 : ∀ u : EisenInt, eisenNormSq u = 1 → eisenAngularRecipInt k u = 1 := fun u hu => by
    unfold eisenAngularRecipInt eisenAngularRecip; rw [eisenRatOfInt_normSq, hu, Int.cast_one, one_pow, inv_one]
    have h6 : ∀ x : EisenRat, x ^ 6 = x * x * x * x * x * x := fun _ => by ring
    have hu6 : eisenRatOfInt u ^ 6 = 1 := by rcases (eisenNormSq_eq_one_iff u).mp hu with rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [h6]; ext <;> simp [eisenRatOfInt, eisenZeta6])
    rw [pow_mul, hu6, one_pow, one_mul]; ext <;> simp [eisenRatScaleQ]
  exact ⟨hnorm, fun z hz => hnorm _ (by rw [eisenRatOfInt_normSq]; exact Int.cast_ne_zero.mpr ((eisenNormSq_pos_iff z).mpr hz).ne'),
    hmul, fun u hu => ⟨hu1 u hu, fun z => by rw [hmul]; exact (congrArg (· * eisenAngularRecip k z) (hu1 u hu)).trans (one_mul _)⟩⟩

-- SECTION 3: SIGNED PROCESSION TRANSPORT & `#009` POSITIVE-AXIS COMPATIBILITY
def gaussQuotJ (α d : GaussRat) : GaussRat := gaussRatDiv α d
theorem gaussQuotJ_unit_transport {v α d : GaussRat} (hv : gaussRatNormSq v ≠ 0) : gaussQuotJ (v ^ 2 * α) (v * d) = v * gaussQuotJ α d := by
  unfold gaussQuotJ gaussRatDiv; rw [show gaussRatInv (v * d) = gaussRatInv d * gaussRatInv v by unfold gaussRatInv; rw [gaussRatConj_mul, gaussRatNormSq_mul, rat_mul_inv, ← gaussRatScaleQ_mul_scale]; ring]
  rw [show (v ^ 2 * α) * (gaussRatInv d * gaussRatInv v) = v * (gaussRatInv v * v) * (α * gaussRatInv d) by ring, gaussRatInv_mul hv, mul_one]

/-- Exact signed procession transport (`v = i` gives `α ↦ -α`; Eisenstein `v = 1 + 2ω` gives `v² = -3`). -/
theorem signed_procession_transport_and_eisen_neg3 :
    (∀ α d e : GaussInt, (d * e = α ↔ (gaussI * d) * (gaussI * e) = -α) ∧ gaussNormSq (gaussI * d) = gaussNormSq d ∧ gaussNormSq (gaussI * e) = gaussNormSq e ∧
      (d = e ↔ gaussI * d = gaussI * e) ∧ (d ≠ 0 → gaussRatDiv (gaussRatOfInt (gaussI * e)) (gaussRatOfInt (gaussI * d)) = gaussRatDiv (gaussRatOfInt e) (gaussRatOfInt d))) ∧
    ((⟨1, 2⟩ : EisenInt) ^ 2 = ⟨-3, 0⟩ ∧ ∀ a d e : EisenInt, (⟨1, 2⟩ * a) ^ 2 = ⟨-3, 0⟩ * a ^ 2 ∧ (⟨1, 2⟩ * d) * (⟨1, 2⟩ * e) = ⟨-3, 0⟩ * (d * e) ∧
      (d ≠ 0 → eisenRatDiv (eisenRatOfInt (⟨1, 2⟩ * e)) (eisenRatOfInt (⟨1, 2⟩ * d)) = eisenRatDiv (eisenRatOfInt e) (eisenRatOfInt d))) := by
  refine ⟨fun α d e => ?_, ?_⟩
  · have hni : gaussNormSq gaussI = 1 := by simp [gaussNormSq, gaussI]
    have hmul_eq : (gaussI * d) * (gaussI * e) = -(d * e) := by rw [show (gaussI * d) * (gaussI * e) = (gaussI * gaussI) * (d * e) by ring, gaussI_sq]; ring
    refine ⟨⟨fun h => by rw [hmul_eq, h], fun h => neg_inj.mp (hmul_eq ▸ h)⟩, by rw [gaussNormSq_mul, hni, one_mul], by rw [gaussNormSq_mul, hni, one_mul],
      ⟨fun h => by rw [h], fun h => by have h1 := congrArg ((-gaussI) * ·) h; rwa [← mul_assoc, ← mul_assoc, show (-gaussI) * gaussI = 1 by ext <;> simp [gaussI], one_mul, one_mul] at h1⟩, fun _ => ?_⟩
    have hi_ns : gaussRatNormSq (gaussRatOfInt gaussI) ≠ 0 := by rw [gaussRatOfInt_normSq, hni]; norm_num
    rw [gaussRatOfInt_mul, gaussRatOfInt_mul]; unfold gaussRatDiv
    rw [show gaussRatInv (gaussRatOfInt gaussI * gaussRatOfInt d) = gaussRatInv (gaussRatOfInt d) * gaussRatInv (gaussRatOfInt gaussI) by unfold gaussRatInv; rw [gaussRatConj_mul, gaussRatNormSq_mul, rat_mul_inv, ← gaussRatScaleQ_mul_scale]; ring]
    rw [show (gaussRatOfInt gaussI * gaussRatOfInt e) * (gaussRatInv (gaussRatOfInt d) * gaussRatInv (gaussRatOfInt gaussI)) = (gaussRatInv (gaussRatOfInt gaussI) * gaussRatOfInt gaussI) * (gaussRatOfInt e * gaussRatInv (gaussRatOfInt d)) by ring, gaussRatInv_mul hi_ns, one_mul]
  · have hv2 : (⟨1, 2⟩ : EisenInt) ^ 2 = ⟨-3, 0⟩ := by ext <;> simp [pow_two]
    refine ⟨hv2, fun a d e => ⟨by rw [mul_pow, hv2], by rw [show (⟨1, 2⟩ * d) * (⟨1, 2⟩ * e) = (⟨1, 2⟩ : EisenInt) ^ 2 * (d * e) by ring, hv2], fun _ => ?_⟩⟩
    have hv_ns : eisenRatNormSq (eisenRatOfInt ⟨1, 2⟩) ≠ 0 := by rw [eisenRatOfInt_normSq]; unfold eisenNormSq; norm_num
    rw [eisenRatOfInt_mul, eisenRatOfInt_mul]; unfold eisenRatDiv
    rw [show eisenRatInv (eisenRatOfInt ⟨1, 2⟩ * eisenRatOfInt d) = eisenRatInv (eisenRatOfInt d) * eisenRatInv (eisenRatOfInt ⟨1, 2⟩) by unfold eisenRatInv; rw [eisenRatConj_mul, eisenRatNormSq_mul, rat_mul_inv, ← eisenRatScaleQ_mul_scale]; ring]
    rw [show (eisenRatOfInt ⟨1, 2⟩ * eisenRatOfInt e) * (eisenRatInv (eisenRatOfInt d) * eisenRatInv (eisenRatOfInt ⟨1, 2⟩)) = (eisenRatInv (eisenRatOfInt ⟨1, 2⟩) * eisenRatOfInt ⟨1, 2⟩) * (eisenRatOfInt e * eisenRatInv (eisenRatOfInt d)) by ring, eisenRatInv_mul hv_ns, one_mul]

/-- **`#009` Positive-Axis Compatibility:** recovers `(squareYV4 a, squareZV4 a)` on positive `ℕ` divisors. -/
theorem positive_axis_compat_squareProcession {a : ℕ} (ha : 2 ≤ a) :
    IsGaussBalancedDivisor ⟨(a : ℤ), 0⟩ ⟨(squareYV4 a : ℤ), 0⟩ ∧ squareYV4 a * squareZV4 a = a ∧ squareYV4 a ≤ squareZV4 a ∧
    (⟨(squareYV4 a : ℤ), 0⟩ : GaussInt) * ⟨(squareZV4 a : ℤ), 0⟩ = ⟨(a : ℤ), 0⟩ ∧ (∀ d : ℕ, 1 ≤ d → IsGaussBalancedDivisor ⟨(a : ℤ), 0⟩ ⟨(d : ℤ), 0⟩ → d ≤ squareYV4 a) := by
  obtain ⟨_, hle_sqrt, hle_z, hprod, hmax⟩ := c06_squareYV4_greatest_le_sqrt ha
  have hy_pos : 1 ≤ squareYV4 a := by by_contra hlt; have hy0 : squareYV4 a = 0 := Nat.eq_zero_of_not_pos (by linarith); rw [hy0, zero_mul] at hprod; linarith
  have h2 : (squareYV4 a : ℤ) * (squareYV4 a : ℤ) ≤ (a : ℤ) := by exact_mod_cast (Nat.mul_le_mul hle_sqrt hle_sqrt).trans (isqrtExec_spec a).1
  refine ⟨⟨⟨by dsimp; exact_mod_cast hy_pos, le_rfl⟩, ⟨⟨(squareZV4 a : ℤ), 0⟩, by ext <;> [ (simp; exact_mod_cast hprod.symm); simp ]⟩,
    by unfold gaussNormSq; simp only [mul_zero, add_zero]; nlinarith [Int.natCast_nonneg (squareYV4 a), Int.natCast_nonneg a]⟩,
    hprod, hle_z, by ext <;> [ (simp; exact_mod_cast hprod); simp ], fun d hd1 ⟨_, ⟨c, hc⟩, hd_sq⟩ => ?_⟩
  have hd_dvd_a : d ∣ a := by
    have him := congrArg GaussInt.im hc; simp at him
    have him0 : c.im = 0 := him.resolve_left (by linarith : d ≠ 0)
    have hre := congrArg GaussInt.re hc; simp [him0] at hre
    exact ⟨c.re.toNat, by exact_mod_cast (by rw [Int.toNat_of_nonneg (by nlinarith [show (0 : ℤ) < (d : ℤ) by exact_mod_cast hd1, Int.natCast_nonneg a])]; exact hre : (a : ℤ) = (d : ℤ) * (c.re.toNat : ℤ))⟩
  have hd_sq_le : d * d ≤ a := by
    unfold gaussNormSq at hd_sq; simp only [mul_zero, add_zero] at hd_sq
    exact_mod_cast (by nlinarith [Int.natCast_nonneg d, Int.natCast_nonneg a] : (d : ℤ) * (d : ℤ) ≤ (a : ℤ))
  exact hmax d hd1 hd_dvd_a (by by_contra hgt; have h1 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt); exact (Nat.not_lt_of_ge ((Nat.mul_le_mul h1 h1).trans hd_sq_le)) (isqrtExec_spec a).2)

-- SECTION 4: `R6-GUARD-P1`, ORIENTED SQUIER SPLIT-PRIME SELECTION & TRICHOTOMY
def IsGaussEqualNormPair (α d e : GaussInt) : Prop := IsGaussBalancedMaxPair α d e ∧ gaussNormSq d = gaussNormSq e
def IsGaussConjAssocPair (d e : GaussInt) : Prop := ∃ u : GaussInt, gaussNormSq u = 1 ∧ e = u * gaussConj d
def IsGaussAssocSquare (α d : GaussInt) : Prop := gaussInPrimaryQ1 d ∧ ∃ u : GaussInt, gaussNormSq u = 1 ∧ α = u * d ^ 2
def IsGaussSquareUnit (u : GaussInt) : Prop := ∃ w : GaussInt, gaussNormSq w = 1 ∧ w ^ 2 = u
def IsGaussLiteralSquareRow (α d e u : GaussInt) : Prop := d = e ∧ IsGaussSquareUnit u ∧ α = u * d * e
def IsEisenEqualNormPair (α d e : EisenInt) : Prop := IsEisenBalancedMaxPair α d e ∧ eisenNormSq d = eisenNormSq e
def IsEisenConjAssocPair (d e : EisenInt) : Prop := ∃ u : EisenInt, eisenNormSq u = 1 ∧ e = u * eisenConj d
def IsEisenAssocSquare (α d : EisenInt) : Prop := eisenInPrimaryS6 d ∧ ∃ u : EisenInt, eisenNormSq u = 1 ∧ α = u * d ^ 2
def IsEisenSquareUnit (u : EisenInt) : Prop := ∃ w : EisenInt, eisenNormSq w = 1 ∧ w ^ 2 = u
def IsEisenLiteralSquareRow (α d e u : EisenInt) : Prop := d = e ∧ IsEisenSquareUnit u ∧ α = u * d * e

private lemma gauss_bal_of_sq_eq {α d e : GaussInt} (u : GaussInt) (hd : gaussInPrimaryQ1 d) (he : gaussInPrimaryQ1 e) (hu : gaussNormSq u = 1) (hfac : α = u * d * e) (hsq : gaussNormSq d * gaussNormSq d = gaussNormSq α) : IsGaussBalancedMaxPair α d e :=
  ⟨⟨hd, ⟨u * e, by rw [hfac]; ring⟩, hsq.le⟩, fun d' ⟨_, _, hd'sq⟩ => by by_contra hgt; nlinarith [gaussNormSq_nonneg d', gaussNormSq_nonneg d], he, u, hu, hfac⟩
private lemma eisen_bal_of_sq_eq {α d e : EisenInt} (u : EisenInt) (hd : eisenInPrimaryS6 d) (he : eisenInPrimaryS6 e) (hu : eisenNormSq u = 1) (hfac : α = u * d * e) (hsq : eisenNormSq d * eisenNormSq d = eisenNormSq α) : IsEisenBalancedMaxPair α d e :=
  ⟨⟨hd, ⟨u * e, by rw [hfac]; ring⟩, hsq.le⟩, fun d' ⟨_, _, hd'sq⟩ => by by_contra hgt; nlinarith [eisenNormSq_nonneg d', eisenNormSq_nonneg d], he, u, hu, hfac⟩

/-- **`R6-GUARD-P1` (4-Level `F_sq` Separation in `GaussInt` and `EisenInt`):** -/
theorem r6_guard_p1_four_level_separation :
    (IsGaussEqualNormPair ⟨15, 20⟩ ⟨3, 4⟩ ⟨5, 0⟩ ∧ ¬ IsGaussConjAssocPair ⟨3, 4⟩ ⟨5, 0⟩) ∧ (IsGaussConjAssocPair ⟨1, 2⟩ ⟨2, 1⟩ ∧ ¬ IsGaussAssocSquare ⟨5, 0⟩ ⟨1, 2⟩) ∧
    (IsGaussAssocSquare ⟨2, 0⟩ ⟨1, 1⟩ ∧ ¬ IsGaussLiteralSquareRow ⟨2, 0⟩ ⟨1, 1⟩ ⟨1, 1⟩ (-gaussI) ∧ ¬ ∃ β : GaussInt, β ^ 2 = ⟨2, 0⟩) ∧
    (IsGaussAssocSquare ⟨50, 0⟩ ⟨5, 5⟩ ∧ IsGaussBalancedMaxPair ⟨50, 0⟩ ⟨7, 1⟩ ⟨1, 7⟩ ∧ ¬ ∃ β : GaussInt, β ^ 2 = ⟨50, 0⟩) ∧
    (IsGaussLiteralSquareRow ⟨25, 0⟩ ⟨5, 0⟩ ⟨5, 0⟩ 1 ∧ IsGaussBalancedMaxPair ⟨25, 0⟩ ⟨5, 0⟩ ⟨5, 0⟩ ∧ IsGaussBalancedMaxPair ⟨25, 0⟩ ⟨3, 4⟩ ⟨4, 3⟩) ∧
    (IsEisenEqualNormPair ⟨56, 21⟩ ⟨7, 0⟩ ⟨8, 3⟩ ∧ ¬ IsEisenConjAssocPair ⟨7, 0⟩ ⟨8, 3⟩) ∧ (IsEisenConjAssocPair ⟨3, 1⟩ ⟨3, 2⟩ ∧ ¬ IsEisenAssocSquare ⟨7, 0⟩ ⟨3, 1⟩) ∧
    (IsEisenAssocSquare ⟨3, 0⟩ ⟨2, 1⟩ ∧ ¬ IsEisenLiteralSquareRow ⟨3, 0⟩ ⟨2, 1⟩ ⟨2, 1⟩ ⟨0, -1⟩ ∧ ¬ ∃ β : EisenInt, β ^ 2 = ⟨3, 0⟩) ∧
    (IsEisenLiteralSquareRow ⟨49, 0⟩ ⟨7, 0⟩ ⟨7, 0⟩ 1 ∧ IsEisenBalancedMaxPair ⟨49, 0⟩ ⟨7, 0⟩ ⟨7, 0⟩ ∧ IsEisenBalancedMaxPair ⟨49, 0⟩ ⟨8, 3⟩ ⟨8, 5⟩) := by
  have hnot_sq_g : ∀ n a : ℤ, a * a < n → n < (a + 1) * (a + 1) → ¬ ∃ β : GaussInt, β ^ 2 = ⟨n, 0⟩ := fun n a hlo hhi ⟨β, hβ⟩ => by
    have hr := congrArg GaussInt.re hβ; have hi := congrArg GaussInt.im hβ; simp [pow_two] at hr hi
    rcases mul_eq_zero.mp (by linarith : β.re * β.im = 0) with h0 | h0; · rw [h0] at hr; nlinarith [sq_nonneg β.im]
    · rw [h0] at hr; rcases le_or_gt β.re 0 with hle0 | hgt0
      · by_cases hle : -β.re ≤ a; · nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ -β.re) hle]
        · nlinarith [mul_self_le_mul_self (by linarith [sq_nonneg a] : 0 ≤ a + 1) (Int.add_one_le_of_lt (lt_of_not_ge hle))]
      · by_cases hle : β.re ≤ a; · nlinarith [mul_self_le_mul_self hgt0.le hle]
        · nlinarith [mul_self_le_mul_self (by linarith [sq_nonneg a] : 0 ≤ a + 1) (Int.add_one_le_of_lt (lt_of_not_ge hle))]
  have hnot_sq_3 : ¬ ∃ β : EisenInt, β ^ 2 = ⟨3, 0⟩ := fun ⟨β, hβ⟩ => by
    have hr := congrArg EisenInt.re hβ; have ho := congrArg EisenInt.om hβ; simp [pow_two] at hr ho
    rcases mul_eq_zero.mp (by linarith : β.om * (2 * β.re - β.om) = 0) with hom0 | h2r
    · rw [hom0] at hr; rcases le_or_gt β.re 0 with _ | _
      · by_cases hle : -β.re ≤ 1; · nlinarith
        · have : 2 ≤ -β.re := Int.add_one_le_of_lt (lt_of_not_ge hle); nlinarith
      · by_cases hle : β.re ≤ 1; · nlinarith
        · have : 2 ≤ β.re := Int.add_one_le_of_lt (lt_of_not_ge hle); nlinarith
    · rw [show β.om = 2 * β.re by linarith] at hr; nlinarith [sq_nonneg β.re]
  refine ⟨⟨⟨gauss_bal_of_sq_eq 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by simp [gaussNormSq]) (by ext <;> norm_num) (by norm_num [gaussNormSq]), by norm_num [gaussNormSq]⟩,
      fun ⟨u, hu, he⟩ => by rcases (gaussNormSq_eq_one_iff u).mp hu with rfl | rfl | rfl | rfl <;> (have hr := congrArg GaussInt.re he; simp [gaussConj, gaussI] at hr)⟩,
    ⟨⟨gaussI, by simp [gaussNormSq, gaussI], by ext <;> simp [gaussConj, gaussI]⟩, fun ⟨_, u, hu, he⟩ => by rcases (gaussNormSq_eq_one_iff u).mp hu with rfl | rfl | rfl | rfl <;> (have hr := congrArg GaussInt.re he; simp [gaussI, pow_two] at hr)⟩,
    ⟨⟨⟨by norm_num, by norm_num⟩, -gaussI, by simp [gaussNormSq, gaussI], by ext <;> simp [gaussI, pow_two]⟩,
      fun ⟨_, ⟨w, hw, hsq⟩, _⟩ => by rcases (gaussNormSq_eq_one_iff w).mp hw with rfl | rfl | rfl | rfl <;> (have hi := congrArg GaussInt.im hsq; simp [gaussI, pow_two] at hi), hnot_sq_g 2 1 (by norm_num) (by norm_num)⟩,
    ⟨⟨⟨by norm_num, by norm_num⟩, -gaussI, by simp [gaussNormSq, gaussI], by ext <;> simp [gaussI, pow_two]⟩,
      gauss_bal_of_sq_eq (-gaussI) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by simp [gaussNormSq, gaussI]) (by ext <;> simp [gaussI]) (by norm_num [gaussNormSq]), hnot_sq_g 50 7 (by norm_num) (by norm_num)⟩,
    ⟨⟨rfl, ⟨1, by simp [gaussNormSq], by ring⟩, by ext <;> norm_num⟩, gauss_bal_of_sq_eq 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by simp [gaussNormSq]) (by ext <;> norm_num) (by norm_num [gaussNormSq]),
      gauss_bal_of_sq_eq (-gaussI) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by simp [gaussNormSq, gaussI]) (by ext <;> simp [gaussI]) (by norm_num [gaussNormSq])⟩,
    ⟨⟨eisen_bal_of_sq_eq 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by simp [eisenNormSq]) (by ext <;> norm_num) (by norm_num [eisenNormSq]), by norm_num [eisenNormSq]⟩,
      fun ⟨u, hu, he⟩ => by rcases (eisenNormSq_eq_one_iff u).mp hu with rfl | rfl | rfl | rfl | rfl | rfl <;> (have hr := congrArg EisenInt.re he; simp [eisenConj, eisenZeta6] at hr)⟩,
    ⟨⟨eisenZeta6, by simp [eisenNormSq, eisenZeta6], by ext <;> simp [eisenConj, eisenZeta6]⟩, fun ⟨_, u, hu, he⟩ => by rcases (eisenNormSq_eq_one_iff u).mp hu with rfl | rfl | rfl | rfl | rfl | rfl <;> (have hr := congrArg EisenInt.re he; simp [eisenZeta6, pow_two] at hr)⟩,
    ⟨⟨⟨by norm_num, by norm_num⟩, ⟨0, -1⟩, by simp [eisenNormSq], by ext <;> simp [pow_two]⟩,
      fun ⟨_, ⟨w, hw, hsq⟩, _⟩ => by rcases (eisenNormSq_eq_one_iff w).mp hw with rfl | rfl | rfl | rfl | rfl | rfl <;> (have hr := congrArg EisenInt.re hsq; have ho := congrArg EisenInt.om hsq; simp [eisenZeta6, pow_two] at hr ho), hnot_sq_3⟩,
    ⟨⟨rfl, ⟨1, by simp [eisenNormSq], by ring⟩, by ext <;> norm_num⟩, eisen_bal_of_sq_eq 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by simp [eisenNormSq]) (by ext <;> norm_num) (by norm_num [eisenNormSq]),
      eisen_bal_of_sq_eq ⟨0, -1⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by simp [eisenNormSq]) (by ext <;> norm_num) (by norm_num [eisenNormSq])⟩⟩

/-- Oriented Squier split-prime Cayley seed `s(d) = d^2 / N(d)`. -/
def squierSplitS (d : GaussInt) : GaussRat := gaussRatOfInt d ^ 2 * gaussRatScaleQ ((gaussNormSq d : ℚ)⁻¹) 1

theorem squierSplitS_cone_and_17_witness :
    (∀ d : GaussInt, 0 < d.im → d.im < d.re → gaussRatNormSq (squierSplitS d) = 1 ∧ squierSplitS d ^ 2 = gaussAngularRecip 1 (gaussRatOfInt d) ∧
      squierSplitS d ≠ 1 ∧ squierSplitS d ≠ -1 ∧ squierSplitS d ≠ gaussRatI ∧ squierSplitS d ≠ -gaussRatI) ∧
    (squierSplitS ⟨4, 1⟩ = ⟨15 / 17, 8 / 17⟩ ∧ squierSplitS ⟨4, 1⟩ ^ 2 = ⟨161 / 289, 240 / 289⟩ ∧ gaussAngularRecip 1 (gaussRatOfInt ⟨4, 1⟩) = ⟨161 / 289, 240 / 289⟩) := by
  have hsq_ang : ∀ d : GaussInt, squierSplitS d ^ 2 = gaussAngularRecip 1 (gaussRatOfInt d) := fun d => by
    unfold squierSplitS gaussAngularRecip; rw [mul_pow, ← pow_mul, show 2 * 2 = 4 * 1 by rfl, pow_two (gaussRatScaleQ _ 1), gaussRatScaleQ_mul_scale, one_mul, ← pow_two, rat_inv_pow, gaussRatOfInt_normSq, show 2 * 1 = 2 by rfl]
  refine ⟨fun d him hlt => ?_, ?_⟩
  · have hd_pos_q : (0 : ℚ) < (gaussNormSq d : ℚ) := by exact_mod_cast (gaussNormSq_pos_iff d).mpr (fun h0 => by rw [h0] at him; simp at him)
    have hns_s : gaussRatNormSq (squierSplitS d) = 1 := by
      have h1 : gaussRatNormSq (squierSplitS d) * gaussRatNormSq (squierSplitS d) = 1 := by rw [← gaussRatNormSq_mul, ← pow_two, hsq_ang]; exact (gaussAngularRecip_normSq_and_unit_invariant 1).1 _ (by rw [gaussRatOfInt_normSq]; exact hd_pos_q.ne')
      nlinarith [show 0 ≤ gaussRatNormSq (squierSplitS d) by unfold gaussRatNormSq; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)]
    have him_q : (0 : ℚ) < (d.im : ℚ) := by exact_mod_cast him
    have hlt_q : (d.im : ℚ) < (d.re : ℚ) := by exact_mod_cast hlt
    have hre_pos : 0 < (squierSplitS d).re := by
      have hre_eq : (squierSplitS d).re = (gaussNormSq d : ℚ)⁻¹ * ((d.re : ℚ) * (d.re : ℚ) - (d.im : ℚ) * (d.im : ℚ)) := by
        unfold squierSplitS; rw [pow_two]; simp [gaussRatScaleQ, gaussRatOfInt]; ring
      rw [hre_eq]; exact mul_pos (inv_pos.mpr hd_pos_q) (by nlinarith [him_q, hlt_q])
    have him_pos : 0 < (squierSplitS d).im := by
      have him_eq : (squierSplitS d).im = (gaussNormSq d : ℚ)⁻¹ * (2 * (d.re : ℚ) * (d.im : ℚ)) := by
        unfold squierSplitS; rw [pow_two]; simp [gaussRatScaleQ, gaussRatOfInt]; ring
      rw [him_eq]; exact mul_pos (inv_pos.mpr hd_pos_q) (by nlinarith [him_q, hlt_q])
    exact ⟨hns_s, hsq_ang d, fun h => by have := congrArg GaussRat.im h; simp at this; linarith, fun h => by have := congrArg GaussRat.re h; simp at this; linarith,
      fun h => by have := congrArg GaussRat.re h; simp [gaussRatI] at this; linarith, fun h => by have := congrArg GaussRat.re h; simp [gaussRatI] at this; linarith⟩
  · have h17 : squierSplitS ⟨4, 1⟩ = ⟨15 / 17, 8 / 17⟩ := by unfold squierSplitS gaussRatOfInt gaussRatScaleQ gaussNormSq; rw [pow_two]; ext <;> simp <;> norm_num
    have h289 : squierSplitS ⟨4, 1⟩ ^ 2 = ⟨161 / 289, 240 / 289⟩ := by rw [h17, pow_two]; ext <;> simp <;> norm_num
    exact ⟨h17, h289, (hsq_ang ⟨4, 1⟩).symm.trans h289⟩

/-- **Gaussian Prime Trichotomy (`p = 2` Ramified, `p ≡ 1 (4)` Oriented Split, `p ≡ 3 (4)` Inert):** -/
theorem gauss_prime_trichotomy {p : ℕ} (hp : Nat.Prime p) :
    (p = 2 → (⟨2, 0⟩ : GaussInt) = (-gaussI) * (⟨1, 1⟩ : GaussInt) ^ 2 ∧ isGaussPrimaryPrime ⟨1, 1⟩ ∧ gaussNormSq ⟨1, 1⟩ = 2) ∧
    (p % 4 = 1 → ∃ d : GaussInt, isGaussPrimaryPrime d ∧ 0 < d.im ∧ d.im < d.re ∧ gaussNormSq d = (p : ℤ) ∧
      (⟨(p : ℤ), 0⟩ : GaussInt) = d * gaussConj d ∧ gaussRatNormSq (squierSplitS d) = 1 ∧ squierSplitS d ^ 2 = gaussAngularRecip 1 (gaussRatOfInt d)) ∧
    (p % 4 = 3 → isGaussPrimaryPrime ⟨(p : ℤ), 0⟩ ∧ gaussNormSq ⟨(p : ℤ), 0⟩ = (p : ℤ) ^ 2) := by
  refine ⟨fun hp2 => by subst hp2; exact ⟨by ext <;> simp [gaussI, pow_two], (gaussPrime_iff_squareCutoff ⟨by norm_num, by norm_num⟩ (by norm_num [gaussNormSq])).mpr fun δ _ hδ2 hsq _ => by unfold gaussNormSq at hδ2 hsq; nlinarith, by norm_num [gaussNormSq]⟩, fun hp1 => ?_, fun hp3 => ?_⟩
  · obtain ⟨π, hπ, hns⟩ := fermat_two_squares_of_prime_mod4_eq1 hp hp1
    have him_ne0 : π.im ≠ 0 := fun h0 => by
      have hsq : π.re ^ 2 = (p : ℤ) := by unfold gaussNormSq at hns; rw [h0, mul_zero, add_zero] at hns; rw [pow_two]; exact hns
      rcases hp.eq_one_or_self_of_dvd _ ⟨π.re.natAbs, by exact_mod_cast (by rw [← Int.natAbs_sq π.re, sq] at hsq; exact hsq.symm : (p : ℤ) = (π.re.natAbs : ℤ) * (π.re.natAbs : ℤ))⟩ with h1 | hs
      · have : π.re * π.re = 1 := by simpa [h1, sq] using (Int.natAbs_sq π.re).symm
        rw [pow_two] at hsq; linarith [hp.two_le]
      · have hpz : (π.re.natAbs : ℤ) = (p : ℤ) := by exact_mod_cast hs
        have hpp : (p : ℤ) * (p : ℤ) = (p : ℤ) := by
          have hsq2 : (π.re.natAbs : ℤ) ^ 2 = (p : ℤ) := (Int.natAbs_sq π.re).trans hsq
          rw [hpz, sq] at hsq2; exact hsq2
        nlinarith [hp.two_le]
    have hne_re_im : π.re ≠ π.im := fun heq => by
      have h2 : 2 * (π.im * π.im) = (p : ℤ) := by unfold gaussNormSq at hns; rw [heq] at hns; linarith
      have h24 := Int.emod_emod_of_dvd (2 * (π.im * π.im)) (by norm_num : (2 : ℤ) ∣ 4); rw [show (2 * (π.im * π.im)) % 4 = 1 by rw [h2]; exact_mod_cast hp1, Int.mul_emod_right] at h24; norm_num at h24
    have him_pos : 0 < π.im := lt_of_le_of_ne hπ.1.2 (Ne.symm him_ne0)
    rcases lt_trichotomy π.im π.re with hlt | heq | hgt
    · have hc := squierSplitS_cone_and_17_witness.1 π him_pos hlt; exact ⟨π, hπ, him_pos, hlt, hns, by rw [gauss_mul_conj_local, hns], hc.1, hc.2.1⟩
    · exact absurd heq.symm hne_re_im
    · set d : GaussInt := ⟨π.im, π.re⟩
      have hns_d : gaussNormSq d = (p : ℤ) := by unfold gaussNormSq d; unfold gaussNormSq at hns; linarith
      have hd_pr : isGaussPrimaryPrime d := by
        rw [gaussPrime_iff_squareCutoff ⟨him_pos, hπ.1.1.le⟩ (by rw [hns_d]; exact_mod_cast hp.two_le)]
        intro δ _ hδ2 hsq ⟨γ, hγ⟩; have hmul : (p : ℤ) = gaussNormSq δ * gaussNormSq γ := by rw [← hns_d, hγ, gaussNormSq_mul]
        rcases hp.eq_one_or_self_of_dvd _ ⟨(gaussNormSq γ).toNat, by rw [← Int.ofNat_inj, Nat.cast_mul, Int.toNat_of_nonneg (gaussNormSq_nonneg δ), Int.toNat_of_nonneg (gaussNormSq_nonneg γ), ← hmul]⟩ with h1 | hp_eq
        · linarith [show gaussNormSq δ = 1 by rw [← Int.toNat_of_nonneg (gaussNormSq_nonneg δ), h1]; rfl]
        · have hδ_eq : gaussNormSq δ = (p : ℤ) := by rw [← Int.toNat_of_nonneg (gaussNormSq_nonneg δ), hp_eq]
          have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
          rw [hns_d, hδ_eq] at hsq
          nlinarith
      have hc := squierSplitS_cone_and_17_witness.1 d hπ.1.1 hgt; exact ⟨d, hd_pr, hπ.1.1, hgt, hns_d, by rw [gauss_mul_conj_local, hns_d], hc.1, hc.2.1⟩
  · refine ⟨(gaussPrime_iff_squareCutoff ⟨Int.natCast_pos.mpr hp.pos, le_rfl⟩ (by unfold gaussNormSq; nlinarith [hp.two_le])).mpr fun δ _ hδ2 hsq ⟨γ, hγ⟩ => ?_, by unfold gaussNormSq; ring⟩
    have hmul : (p : ℤ) * (p : ℤ) = gaussNormSq δ * gaussNormSq γ := by have h := congrArg gaussNormSq hγ; rw [gaussNormSq_mul] at h; simpa [gaussNormSq] using h
    unfold gaussNormSq at hsq; simp only [mul_zero, add_zero] at hsq; set d := (gaussNormSq δ).toNat
    have hd2 : 2 ≤ d := by exact_mod_cast (by rw [Int.toNat_of_nonneg (by linarith)]; exact hδ2 : 2 ≤ (d : ℤ))
    have hd_le : d ≤ p := by have : d * d ≤ p * p := by rw [← Int.ofNat_le, Nat.cast_mul, Int.toNat_of_nonneg (by linarith)]; exact hsq
                             nlinarith
    have hm := Nat.minFac_prime (by linarith : d ≠ 1)
    have hdp : d = p := le_antisymm hd_le (((hp.eq_one_or_self_of_dvd d.minFac ((hm.dvd_mul.mp (dvd_trans (Nat.minFac_dvd d) (Int.ofNat_dvd.mp (by dsimp only [d]; rw [Int.toNat_of_nonneg (by linarith)]; exact ⟨gaussNormSq γ, by push_cast; exact hmul⟩)))).elim id id)).resolve_left hm.ne_one) ▸ Nat.minFac_le (by linarith))
    have hδ_eq : gaussNormSq δ = (p : ℤ) := by rw [← Int.toNat_of_nonneg (by linarith : 0 ≤ gaussNormSq δ)]; exact congrArg Nat.cast hdp
    have hmod : (δ.re * δ.re + δ.im * δ.im) % 4 = 3 := by unfold gaussNormSq at hδ_eq; rw [hδ_eq]; exact_mod_cast hp3
    have hsq4 : ∀ x : ℤ, (x * x) % 4 = 0 ∨ (x * x) % 4 = 1 := fun x => by
      have hx := Int.mul_ediv_add_emod x 2; have h0 := Int.emod_nonneg x (by norm_num : (2 : ℤ) ≠ 0); have h2 := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 2)
      by_cases hr : x % 2 = 0
      · left
        have hdiv : x = 2 * (x / 2) := by linarith
        have hsq4' : x * x = 4 * ((x / 2) * (x / 2)) := by
          conv_lhs => rw [hdiv]
          ring
        rw [hsq4', Int.mul_emod_right]
      · right
        have hr1 : x % 2 = 1 := le_antisymm (by linarith) (Int.add_one_le_of_lt (lt_of_le_of_ne h0 (Ne.symm hr)))
        have hdiv : x = 2 * (x / 2) + 1 := by linarith
        have hsq4' : x * x = 4 * ((x / 2) * (x / 2) + (x / 2)) + 1 := by
          conv_lhs => rw [hdiv]
          ring
        rw [hsq4', add_comm, Int.add_mul_emod_self_left]; norm_num
    rcases hsq4 δ.re with ha | ha <;> rcases hsq4 δ.im with hb | hb <;> rw [Int.add_emod, ha, hb] at hmod <;> norm_num at hmod

/-- **Master Summary Theorem for Run 6 Imaginary 5UP Dual-Procession Bridge:** -/
theorem imaginary_fiveup_dual_procession_summary :
    (∀ z : GaussRat, gaussRatNormSq z ≠ 0 → gaussRatInv z * z = 1) ∧ (∀ z : EisenRat, eisenRatNormSq z ≠ 0 → eisenRatInv z * z = 1) ∧
    (∀ π₀ π : GaussInt, isGaussPrimaryPrime π₀ → isGaussPrimaryPrime π → gaussNormSq π = gaussNormSq π₀ → π = π₀ ∨ π = gaussNormConj π₀) ∧
    (∀ π₀ π : EisenInt, isEisenPrimaryPrime π₀ → isEisenPrimaryPrime π → eisenNormSq π = eisenNormSq π₀ → π = π₀ ∨ π = eisenNormConj π₀) ∧
    (∀ a b : GaussInt, gaussInPrimaryQ1 a → gaussInPrimaryQ1 b → ∃ u : GaussInt, (u = 1 ∨ u = -gaussI) ∧ gaussPrimaryPart (a * b) = u * (a * b)) ∧
    (∀ a b : EisenInt, eisenInPrimaryS6 a → eisenInPrimaryS6 b → ∃ u : EisenInt, (u = 1 ∨ u = -eisenOmega) ∧ eisenPrimaryPart (a * b) = u * (a * b)) ∧
    (∀ (k : ℕ) (u : GaussInt), gaussNormSq u = 1 → gaussAngularRecipInt k u = 1) ∧ (∀ (k : ℕ) (u : EisenInt), eisenNormSq u = 1 → eisenAngularRecipInt k u = 1) ∧
    (∀ {v α d : GaussRat}, gaussRatNormSq v ≠ 0 → gaussQuotJ (v ^ 2 * α) (v * d) = v * gaussQuotJ α d) ∧
    (∀ a : ℕ, 2 ≤ a → squareYV4 a * squareZV4 a = a ∧ ∀ d : ℕ, 1 ≤ d → IsGaussBalancedDivisor ⟨(a : ℤ), 0⟩ ⟨(d : ℤ), 0⟩ → d ≤ squareYV4 a) ∧
    (squierSplitS ⟨4, 1⟩ = ⟨15 / 17, 8 / 17⟩ ∧ squierSplitS ⟨4, 1⟩ ^ 2 = ⟨161 / 289, 240 / 289⟩) ∧
    (∀ p : ℕ, Nat.Prime p → p % 4 = 1 → ∃ d : GaussInt, isGaussPrimaryPrime d ∧ 0 < d.im ∧ d.im < d.re ∧ gaussNormSq d = (p : ℤ) ∧ squierSplitS d ^ 2 = gaussAngularRecip 1 (gaussRatOfInt d)) :=
  ⟨fun _ hz => gaussRatInv_mul hz, fun _ hz => eisenRatInv_mul hz, minimalOwnerFiber_card_le_two.1, minimalOwnerFiber_card_le_two.2,
   fun a b ha hb => let ⟨u, hu, hp, _⟩ := dual2D_oneBit_chiral_carries.1 a b ha hb; ⟨u, hu, hp⟩, fun a b ha hb => let ⟨u, hu, hp, _⟩ := dual2D_oneBit_chiral_carries.2 a b ha hb; ⟨u, hu, hp⟩,
   fun k u hu => (gaussAngularRecip_normSq_and_unit_invariant k).2.2.2 u hu |>.1, fun k u hu => (eisenAngularRecip_normSq_and_unit_invariant k).2.2.2 u hu |>.1,
   fun hv => gaussQuotJ_unit_transport hv, fun _ ha => ⟨(positive_axis_compat_squareProcession ha).2.1, (positive_axis_compat_squareProcession ha).2.2.2.2⟩,
   ⟨squierSplitS_cone_and_17_witness.2.1, squierSplitS_cone_and_17_witness.2.2.1⟩, fun _ hp hp1 => let ⟨d, hd, hi, hlt, hns, _, _, hsq⟩ := (gauss_prime_trichotomy hp).2.1 hp1; ⟨d, hd, hi, hlt, hns, hsq⟩⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryFiveUPDualProcessionBridge
