module

public import TwinPrimes.SignedPolignacTwinBridge
public import Operations.OMC.SignedOMC5iBER_Arithmetic
public import RiemannHypothesis.SingleSourceFlickerAndGaussBurau
public import FlickerWaveform.EuclideanAnchorBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ProjRatCayleyEscapeBridge

@[expose] public section

open ExactFlickerTheorem.TwinPrimes.SignedPolignacTwinBridge
  (IsSignedOMCTargetPair postBangZeroNegSqStruckLanes
   signedOMCTargetPair_trichotomy_across_bangZero
   postBangZero_eight_of_eight_wheel_sqa_immune_of_mod_six_eq_two)
open ExactFlickerTheorem.Operations.OMC.SignedOMC5iBER_Arithmetic (signedOMCComplement)
open ExactFlickerTheorem.Operations.OMC.NegativePseudoPrimeParityBridge (mod30WheelLanes)
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau (GaussInt)
open ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge (lcmAnchorNat lcmAnchorNat_pos)

/-!
# `G2.64` — Projective Rational Cayley Cone, Plücker–Ptolemy Insertion Drop, `MobiusZ2` & `J-ESC`
Pure discrete (`ℤ / ℕ / ZMod`, `LAW-4` & `LAW-5` clean) projective-rational Cayley geometry bridge
wiring `#119` `GaussInt`, `#138`/`#149` `J-ESC` trichotomy & Mod-30 `8/8` wheel immunity, and `#151` `lcmAnchorNat`.
-/

-- SECTION 1: `ProjRat` & CANONICAL CONSTRUCTORS

/-- Homogeneous projective rational `(p : q)` with non-vanishing coordinate pair. -/
structure ProjRat where
  p : ℤ
  q : ℤ
  ne_zero : ¬ (p = 0 ∧ q = 0)
  deriving DecidableEq, Repr

theorem ProjRat.ext {u v : ProjRat} (hp : u.p = v.p) (hq : u.q = v.q) : u = v := by
  cases u; cases v; simp only at hp hq; subst hp; subst hq; rfl

def ProjRat.Equiv (u v : ProjRat) : Prop := u.p * v.q = v.p * u.q
def ProjRat.zeroP : ProjRat := ⟨0, 1, fun h => one_ne_zero h.2⟩
def ProjRat.infP : ProjRat := ⟨1, 0, fun h => one_ne_zero h.1⟩
def ProjRat.oneP : ProjRat := ⟨1, 1, fun h => one_ne_zero h.1⟩
def ProjRat.negOneP : ProjRat := ⟨-1, 1, fun h => one_ne_zero h.2⟩
def ProjRat.ofFrame (M : ℕ) (hM : 0 < M) (r : ℤ) : ProjRat :=
  ⟨r, (M : ℤ), fun h => (Int.natCast_pos.mpr hM).ne' h.2⟩
def ProjRat.ofInt (n : ℤ) : ProjRat := ⟨n, 1, fun h => one_ne_zero h.2⟩
def ProjRat.ofLcmAnchor (m : ℕ) (r : ℤ) : ProjRat :=
  ProjRat.ofFrame (lcmAnchorNat m) (lcmAnchorNat_pos m) r
def ProjRat.neg (u : ProjRat) : ProjRat :=
  ⟨-u.p, u.q, fun h => u.ne_zero ⟨neg_eq_zero.mp h.1, h.2⟩⟩
def ProjRat.inv (u : ProjRat) : ProjRat :=
  ⟨u.q, u.p, fun h => u.ne_zero ⟨h.2, h.1⟩⟩

-- SECTION 2: `CayleyCone`, PLÜCKER–PTOLEMY & INSERTION-DROP ENERGY IDENTITY

/-- Integer Cayley cone triple `(xNum, yNum, norm) = (q² - p², 2qp, q² + p²)`. -/
@[ext]
structure CayleyCone where
  xNum : ℤ
  yNum : ℤ
  norm : ℤ
  deriving DecidableEq, Repr

def ProjRat.cayleyCone (u : ProjRat) : CayleyCone :=
  ⟨u.q ^ 2 - u.p ^ 2, 2 * u.q * u.p, u.q ^ 2 + u.p ^ 2⟩

def pluckerDet (u v : ProjRat) : ℤ := u.p * v.q - v.p * u.q
def projDot (u v : ProjRat) : ℤ := u.q * v.q + u.p * v.p
def ProjRat.projNorm (u : ProjRat) : ℤ := u.q ^ 2 + u.p ^ 2

theorem projNorm_pos (u : ProjRat) : 0 < u.projNorm := by
  unfold ProjRat.projNorm
  have sq_pos_of_ne : ∀ z : ℤ, z ≠ 0 → 0 < z ^ 2 := fun z hz => by
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · rw [sq]; exact mul_pos_of_neg_of_neg hlt hlt
    · rw [sq]; exact mul_pos hgt hgt
  by_cases hp : u.p = 0
  · have hq2 := sq_pos_of_ne u.q (fun hq => u.ne_zero ⟨hp, hq⟩)
    have hp2 := sq_nonneg u.p
    linarith
  · have hp2 := sq_pos_of_ne u.p hp
    have hq2 := sq_nonneg u.q
    linarith

theorem cayleyCone_pythagoras (u : ProjRat) :
    u.cayleyCone.xNum ^ 2 + u.cayleyCone.yNum ^ 2 = u.cayleyCone.norm ^ 2 := by
  unfold ProjRat.cayleyCone; ring

theorem cayleyCone_equiv_scale (u v : ProjRat) (h : u.Equiv v) :
    u.cayleyCone.xNum * v.cayleyCone.norm = v.cayleyCone.xNum * u.cayleyCone.norm ∧
    u.cayleyCone.yNum * v.cayleyCone.norm = v.cayleyCone.yNum * u.cayleyCone.norm := by
  unfold ProjRat.Equiv at h
  unfold ProjRat.cayleyCone
  dsimp only
  have hx : (u.cayleyCone.xNum) * (v.cayleyCone.norm) -
      (v.cayleyCone.xNum) * (u.cayleyCone.norm) =
      2 * (u.q * v.p + u.p * v.q) * (v.p * u.q - u.p * v.q) := by
    dsimp only [ProjRat.cayleyCone]; ring
  have hy : (u.cayleyCone.yNum) * (v.cayleyCone.norm) -
      (v.cayleyCone.yNum) * (u.cayleyCone.norm) =
      2 * (u.q * v.q - u.p * v.p) * (u.p * v.q - v.p * u.q) := by
    dsimp only [ProjRat.cayleyCone]; ring
  rw [h, sub_self, mul_zero] at hx hy
  exact ⟨sub_eq_zero.mp hx, sub_eq_zero.mp hy⟩

theorem cayleyCone_poles_and_pivots :
    ProjRat.zeroP.cayleyCone = ⟨1, 0, 1⟩ ∧
    ProjRat.infP.cayleyCone = ⟨-1, 0, 1⟩ ∧
    ProjRat.oneP.cayleyCone = ⟨0, 2, 2⟩ ∧
    ProjRat.negOneP.cayleyCone = ⟨0, -2, 2⟩ := by
  unfold ProjRat.cayleyCone ProjRat.zeroP ProjRat.infP ProjRat.oneP ProjRat.negOneP
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext <;> norm_num)

theorem cayleyCone_neg (u : ProjRat) :
    u.neg.cayleyCone = ⟨u.cayleyCone.xNum, -u.cayleyCone.yNum, u.cayleyCone.norm⟩ := by
  unfold ProjRat.cayleyCone ProjRat.neg; ext <;> dsimp only <;> ring

theorem cayleyCone_inv (u : ProjRat) :
    u.inv.cayleyCone = ⟨-u.cayleyCone.xNum, u.cayleyCone.yNum, u.cayleyCone.norm⟩ := by
  unfold ProjRat.cayleyCone ProjRat.inv; ext <;> dsimp only <;> ring

theorem plucker_ptolemy_identity (u₁ u₂ u₃ u₄ : ProjRat) :
    pluckerDet u₁ u₃ * pluckerDet u₂ u₄ =
      pluckerDet u₁ u₂ * pluckerDet u₃ u₄ + pluckerDet u₁ u₄ * pluckerDet u₂ u₃ := by
  unfold pluckerDet; ring

theorem projRat_insertion_drop_identity (u v w : ProjRat) :
    4 * (pluckerDet u w) ^ 2 * v.projNorm -
    4 * (pluckerDet u v) ^ 2 * w.projNorm -
    4 * (pluckerDet v w) ^ 2 * u.projNorm =
    8 * pluckerDet u v * pluckerDet v w * projDot u w := by
  unfold pluckerDet ProjRat.projNorm projDot; ring

theorem projRat_ofFrame_insertion_drop (M : ℕ) (hM : 0 < M) (x y z : ℤ) :
    let u := ProjRat.ofFrame M hM x
    let v := ProjRat.ofFrame M hM y
    let w := ProjRat.ofFrame M hM z
    4 * (pluckerDet u w) ^ 2 * v.projNorm -
    4 * (pluckerDet u v) ^ 2 * w.projNorm -
    4 * (pluckerDet v w) ^ 2 * u.projNorm =
    8 * (M : ℤ) ^ 2 * (y - x) * (z - y) * ((M : ℤ) ^ 2 + x * z) := by
  dsimp only; rw [projRat_insertion_drop_identity]
  unfold pluckerDet projDot ProjRat.ofFrame; dsimp only; ring

theorem projRat_ofFrame_secant_parabola (M : ℕ) (hM : 0 < M) (r : ℤ) :
    let u := ProjRat.ofFrame M hM r
    u.cayleyCone.xNum = ((M : ℤ) - r) * ((M : ℤ) + r) ∧
    u.cayleyCone.norm - u.cayleyCone.yNum = ((M : ℤ) - r) ^ 2 ∧
    u.cayleyCone.norm + u.cayleyCone.yNum = ((M : ℤ) + r) ^ 2 := by
  unfold ProjRat.cayleyCone ProjRat.ofFrame; dsimp only; refine ⟨?_, ?_, ?_⟩ <;> ring

-- SECTION 3: UNIMODULAR `MobiusZ2` ACTION

/-- Integer `2 × 2` unimodular Möbius matrix with `det ∈ {+1, -1}`. -/
structure MobiusZ2 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  det_unit : a * d - b * c = 1 ∨ a * d - b * c = -1
  deriving DecidableEq, Repr

theorem MobiusZ2.ext {A B : MobiusZ2}
    (ha : A.a = B.a) (hb : A.b = B.b) (hc : A.c = B.c) (hd : A.d = B.d) : A = B := by
  cases A; cases B; simp only at ha hb hc hd; subst ha; subst hb; subst hc; subst hd; rfl

def MobiusZ2.idM : MobiusZ2 := ⟨1, 0, 0, 1, Or.inl (by norm_num)⟩

def MobiusZ2.mul (A B : MobiusZ2) : MobiusZ2 where
  a := A.a * B.a + A.b * B.c
  b := A.a * B.b + A.b * B.d
  c := A.c * B.a + A.d * B.c
  d := A.c * B.b + A.d * B.d
  det_unit := by
    have hmul : (A.a * B.a + A.b * B.c) * (A.c * B.b + A.d * B.d) -
        (A.a * B.b + A.b * B.d) * (A.c * B.a + A.d * B.c) =
        (A.a * A.d - A.b * A.c) * (B.a * B.d - B.b * B.c) := by ring
    rw [hmul]
    rcases A.det_unit with hA | hA <;> rcases B.det_unit with hB | hB <;> rw [hA, hB]
    · left; norm_num
    · right; norm_num
    · right; norm_num
    · left; norm_num

def MobiusZ2.act (A : MobiusZ2) (u : ProjRat) : ProjRat where
  p := A.a * u.p + A.b * u.q
  q := A.c * u.p + A.d * u.q
  ne_zero := by
    rintro ⟨hp, hq⟩
    have hdetp : (A.a * A.d - A.b * A.c) * u.p =
        A.d * (A.a * u.p + A.b * u.q) - A.b * (A.c * u.p + A.d * u.q) := by ring
    have hdetq : (A.a * A.d - A.b * A.c) * u.q =
        -A.c * (A.a * u.p + A.b * u.q) + A.a * (A.c * u.p + A.d * u.q) := by ring
    have hp0 : (A.a * A.d - A.b * A.c) * u.p = 0 := by rw [hdetp, hp, hq]; ring
    have hq0 : (A.a * A.d - A.b * A.c) * u.q = 0 := by rw [hdetq, hp, hq]; ring
    rcases A.det_unit with h1 | hm1
    · rw [h1] at hp0 hq0; exact u.ne_zero ⟨by linarith, by linarith⟩
    · rw [hm1] at hp0 hq0; exact u.ne_zero ⟨by linarith, by linarith⟩

def MobiusZ2.negM : MobiusZ2 := ⟨-1, 0, 0, 1, Or.inr (by norm_num)⟩
def MobiusZ2.invM : MobiusZ2 := ⟨0, 1, 1, 0, Or.inr (by norm_num)⟩
def MobiusZ2.reflM (E : ℤ) : MobiusZ2 := ⟨-1, E, 0, 1, Or.inr (by norm_num)⟩
def MobiusZ2.transM (T : ℤ) : MobiusZ2 := ⟨1, T, 0, 1, Or.inl (by norm_num)⟩

theorem reflM_involutive (E : ℤ) (u : ProjRat) :
    (MobiusZ2.reflM E).act ((MobiusZ2.reflM E).act u) = u := by
  apply ProjRat.ext <;> unfold MobiusZ2.act MobiusZ2.reflM <;> dsimp only <;> ring

theorem reflM_comp_eq_transM (E₁ E₂ : ℤ) :
    (MobiusZ2.reflM E₂).mul (MobiusZ2.reflM E₁) = MobiusZ2.transM (E₂ - E₁) := by
  apply MobiusZ2.ext <;> unfold MobiusZ2.mul MobiusZ2.reflM MobiusZ2.transM <;> dsimp only <;> ring

theorem reflM_fix_inf (E : ℤ) :
    ((MobiusZ2.reflM E).act ProjRat.infP).Equiv ProjRat.infP := by
  unfold ProjRat.Equiv MobiusZ2.act MobiusZ2.reflM ProjRat.infP; dsimp only; ring

theorem reflM_fix_midpoint (M : ℤ) :
    (MobiusZ2.reflM (2 * M)).act (ProjRat.ofInt M) = ProjRat.ofInt M := by
  apply ProjRat.ext <;> unfold MobiusZ2.act MobiusZ2.reflM ProjRat.ofInt <;> dsimp only <;> ring

-- SECTION 4: `J-ESC` SEMICIRCLE TRICHOTOMY & MOD-30 WHEEL IMMUNITY (`#149`)

/-- **Cayley Semicircle Trichotomy for `Route J-ESC`:** `reflM E` maps `ofInt p₁` to `(E - p₁ : 1)`
    whose Cayley ordinate `yNum = 2 * (E - p₁)` separates pre-`!0`, `!0`, and post-`!0`. -/
theorem projRat_jEsc_semicircle_trichotomy (E : ℤ) (p₁ : ℕ) :
    let v := (MobiusZ2.reflM E).act (ProjRat.ofInt (p₁ : ℤ))
    v.p = E - (p₁ : ℤ) ∧
    v.q = 1 ∧
    v.cayleyCone.yNum = 2 * (E - (p₁ : ℤ)) ∧
    (0 < v.cayleyCone.yNum ↔ (p₁ : ℤ) < E) ∧
    ((v.cayleyCone.yNum = 0 ∧ 0 < v.cayleyCone.xNum) ↔ (p₁ : ℤ) = E) ∧
    (v.cayleyCone.yNum < 0 ↔ E < (p₁ : ℤ)) := by
  dsimp only
  have hp : ((MobiusZ2.reflM E).act (ProjRat.ofInt (p₁ : ℤ))).p = E - (p₁ : ℤ) := by
    unfold MobiusZ2.act MobiusZ2.reflM ProjRat.ofInt; dsimp only; ring
  have hq : ((MobiusZ2.reflM E).act (ProjRat.ofInt (p₁ : ℤ))).q = 1 := by
    unfold MobiusZ2.act MobiusZ2.reflM ProjRat.ofInt; dsimp only; ring
  have hy : ((MobiusZ2.reflM E).act (ProjRat.ofInt (p₁ : ℤ))).cayleyCone.yNum =
      2 * (E - (p₁ : ℤ)) := by unfold ProjRat.cayleyCone; rw [hp, hq]; ring
  have hx : ((MobiusZ2.reflM E).act (ProjRat.ofInt (p₁ : ℤ))).cayleyCone.xNum =
      1 - (E - (p₁ : ℤ)) ^ 2 := by unfold ProjRat.cayleyCone; rw [hp, hq]; ring
  refine ⟨hp, hq, hy, ?_, ?_, ?_⟩
  · rw [hy]; constructor <;> intro h <;> linarith
  · rw [hy, hx]; constructor
    · rintro ⟨hy0, _⟩; linarith
    · intro heq; have h0 : E - (p₁ : ℤ) = 0 := by linarith
      rw [h0]; norm_num
  · rw [hy]; constructor <;> intro h <;> linarith

/-- Wires `#149` `IsSignedOMCTargetPair`, `SignedQRSignature` quotient separation, and
    `E % 6 = 2` Mod-30 `8/8` wheel square immunity directly onto the Cayley semicircle split. -/
theorem projRat_signedOMCTargetPair_semicircle_and_wheel_immunity
    (E : ℤ) (p₁ W : ℕ) (hW : 1 ≤ W) (hpair : IsSignedOMCTargetPair E p₁) :
    let v := (MobiusZ2.reflM E).act (ProjRat.ofInt (p₁ : ℤ))
    v.p = signedOMCComplement E (p₁ : ℤ) ∧
    v.cayleyCone.yNum ≠ 0 ∧
    ((0 < v.cayleyCone.yNum ∧
       0 < signedOMCComplement E (p₁ : ℤ) ∧
       0 ≤ (Topologies.SignedModularSignatures.signedQRSignatureOf
         (signedOMCComplement E (p₁ : ℤ)) W).quotient ∧
       ∃ p₂ : ℕ, Nat.Prime p₂ ∧ 0 < p₂ ∧ E = (p₁ : ℤ) + (p₂ : ℤ)) ∨
     (v.cayleyCone.yNum < 0 ∧
       signedOMCComplement E (p₁ : ℤ) < 0 ∧
       (Topologies.SignedModularSignatures.signedQRSignatureOf
         (signedOMCComplement E (p₁ : ℤ)) W).quotient < 0 ∧
       ∃ p₂ : ℕ, Nat.Prime p₂ ∧ 0 < p₂ ∧ E = (p₁ : ℤ) - (p₂ : ℤ))) ∧
    (E % 6 = 2 →
      (sdiff mod30WheelLanes (postBangZeroNegSqStruckLanes E)).card = 8 ∧
      ∀ T : ℕ, ((p₁ : ℤ) % 30) ∈ mod30WheelLanes →
        T % 2 ≠ 0 → T % 3 ≠ 0 → T % 5 ≠ 0 →
        signedOMCComplement E (p₁ : ℤ) ≠ -((T * T : ℕ) : ℤ)) := by
  dsimp only
  have hsemi := projRat_jEsc_semicircle_trichotomy E p₁
  dsimp only at hsemi
  rcases hsemi with ⟨hp, _, hy, hpos_iff, _, hneg_iff⟩
  have htri := signedOMCTargetPair_trichotomy_across_bangZero E p₁ W hW hpair
  have hp_eq : ((MobiusZ2.reflM E).act (ProjRat.ofInt (p₁ : ℤ))).p =
      signedOMCComplement E (p₁ : ℤ) := by rw [hp]; rfl
  have hy_ne : ((MobiusZ2.reflM E).act (ProjRat.ofInt (p₁ : ℤ))).cayleyCone.yNum ≠ 0 := by
    intro hy0; apply htri.1; rw [hy] at hy0; linarith
  refine ⟨hp_eq, hy_ne, ?_, ?_⟩
  · rcases htri.2 with ⟨hlt, hcomp, hq, hwit⟩ | ⟨hgt, hcomp, hq, hwit⟩
    · exact Or.inl ⟨hpos_iff.mpr hlt, hcomp, hq, hwit⟩
    · exact Or.inr ⟨hneg_iff.mpr hgt, hcomp, hq, hwit⟩
  · intro hE
    have h149 := postBangZero_eight_of_eight_wheel_sqa_immune_of_mod_six_eq_two E hE
    exact ⟨h149.2.2.1, fun T hpW h2 h3 h5 => h149.2.2.2 p₁ T hpW h2 h3 h5⟩

-- SECTION 5: `#119` `GaussInt` SQUARING & MODULAR GAUSSIAN POLE LAW

theorem projRat_gaussInt_sq_eq_cayleyCone (u : ProjRat) :
    let z : GaussInt := ⟨u.q, u.p⟩
    (z * z).re = u.cayleyCone.xNum ∧
    (z * z).im = u.cayleyCone.yNum ∧
    Topologies.Domains.SignedIntegerDomains.gaussNormSq z = u.cayleyCone.norm := by
  unfold ProjRat.cayleyCone Topologies.Domains.SignedIntegerDomains.gaussNormSq
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring

/-- **Modular Gaussian Pole Exclusion (`q ≡ 3 mod 4`, `q ∤ M`):**
    No inert prime `q ≡ 3 mod 4` coprime to frame anchor `M` can divide `projNorm (ofFrame M hM r)`. -/
theorem projNorm_mod_ne_zero_of_mod4_eq_three
    (q M : ℕ) (hM : 0 < M) (r : ℤ) (hq : Nat.Prime q) (hq4 : q % 4 = 3)
    (hndvd : ¬ (q ∣ M)) :
    ¬ ((q : ℤ) ∣ (ProjRat.ofFrame M hM r).projNorm) := by
  intro hsum
  unfold ProjRat.projNorm ProjRat.ofFrame at hsum; dsimp only at hsum
  have : Fact q.Prime := ⟨hq⟩
  have hndvdZ : ¬ ((q : ℤ) ∣ (M : ℤ)) := fun h => hndvd (Int.natCast_dvd_natCast.mp h)
  have hM0 : (M : ZMod q) ≠ 0 := fun h0 =>
    hndvdZ ((ZMod.intCast_zmod_eq_zero_iff_dvd (M : ℤ) q).mp (by simpa using h0))
  have hsq0 : (((M : ℤ) ^ 2 + r ^ 2 : ℤ) : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hsum
  push_cast at hsq0
  have hr2 : (r : ZMod q) ^ 2 = -(M : ZMod q) ^ 2 := eq_neg_of_add_eq_zero_right hsq0
  have hr0 : (r : ZMod q) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hr2
    exact pow_ne_zero 2 hM0 (neg_eq_zero.mp hr2.symm)
  set k := q / 4
  have hdm : 4 * k + 3 = q := by have h := Nat.div_add_mod q 4; rw [hq4] at h; exact h
  have hq_eq : q - 1 = 2 * (2 * k + 1) := by
    rw [← hdm]; show (4 * k + 2 + 1) - 1 = 2 * (2 * k + 1); rw [Nat.add_sub_cancel]; ring
  have hpow_r : (r : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hr0
  have hpow_M : (M : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hM0
  have hneg : (1 : ZMod q) = -1 := by
    calc (1 : ZMod q) = (r : ZMod q) ^ (2 * (2 * k + 1)) := by rw [← hq_eq, hpow_r]
      _ = ((r : ZMod q) ^ 2) ^ (2 * k + 1) := by rw [pow_mul]
      _ = (-(M : ZMod q) ^ 2) ^ (2 * k + 1) := by rw [hr2]
      _ = -(((M : ZMod q) ^ 2) ^ (2 * k + 1)) := by
            rw [neg_pow, show (-1 : ZMod q) ^ (2 * k + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]
            ring
      _ = -((M : ZMod q) ^ (q - 1)) := by rw [← pow_mul, ← hq_eq]
      _ = -1 := by rw [hpow_M]
  have h2z : ((2 : ℤ) : ZMod q) = 0 := by
    push_cast; calc (2 : ZMod q) = 1 + 1 := by norm_num
      _ = 1 + (-1) := congrArg (1 + ·) hneg
      _ = 0 := by ring
  have hle2 : q ≤ 2 := Nat.le_of_dvd (by norm_num)
    (Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 q).mp h2z))
  linarith

/-- **Endpoint-Strike Pole Lock:** whenever `q ∣ (M - r)` or `q ∣ (M + r)`, `q` divides `xNum`
    and aligns with a tangent pole `yNum - norm = -(M - r)²` or `yNum + norm = (M + r)²`. -/
theorem projRat_endpoint_strike_pole_lock (q : ℤ) (M : ℕ) (hM : 0 < M) (r : ℤ)
    (hstrike : q ∣ ((M : ℤ) - r) ∨ q ∣ ((M : ℤ) + r)) :
    let u := ProjRat.ofFrame M hM r
    q ∣ u.cayleyCone.xNum ∧
    (q ∣ (u.cayleyCone.yNum - u.cayleyCone.norm) ∨
     q ∣ (u.cayleyCone.yNum + u.cayleyCone.norm)) := by
  unfold ProjRat.cayleyCone ProjRat.ofFrame; dsimp only
  have hx : (M : ℤ) ^ 2 - r ^ 2 = ((M : ℤ) - r) * ((M : ℤ) + r) := by ring
  have hsub : 2 * (M : ℤ) * r - ((M : ℤ) ^ 2 + r ^ 2) = -(((M : ℤ) - r) * ((M : ℤ) - r)) := by ring
  have hadd : 2 * (M : ℤ) * r + ((M : ℤ) ^ 2 + r ^ 2) = ((M : ℤ) + r) * ((M : ℤ) + r) := by ring
  rcases hstrike with hm | hp
  · refine ⟨?_, Or.inl ?_⟩
    · rw [hx]; exact dvd_mul_of_dvd_left hm _
    · rw [hsub, dvd_neg]; exact dvd_mul_of_dvd_left hm _
  · refine ⟨?_, Or.inr ?_⟩
    · rw [hx]; exact dvd_mul_of_dvd_right hp _
    · rw [hadd]; exact dvd_mul_of_dvd_left hp _

end

#print axioms ProjRat.ext
#print axioms projNorm_pos
#print axioms cayleyCone_pythagoras
#print axioms cayleyCone_equiv_scale
#print axioms cayleyCone_poles_and_pivots
#print axioms cayleyCone_neg
#print axioms cayleyCone_inv
#print axioms plucker_ptolemy_identity
#print axioms projRat_insertion_drop_identity
#print axioms projRat_ofFrame_insertion_drop
#print axioms projRat_ofFrame_secant_parabola
#print axioms MobiusZ2.ext
#print axioms reflM_involutive
#print axioms reflM_comp_eq_transM
#print axioms reflM_fix_inf
#print axioms reflM_fix_midpoint
#print axioms projRat_jEsc_semicircle_trichotomy
#print axioms projRat_signedOMCTargetPair_semicircle_and_wheel_immunity
#print axioms projRat_gaussInt_sq_eq_cayleyCone
#print axioms projNorm_mod_ne_zero_of_mod4_eq_three
#print axioms projRat_endpoint_strike_pole_lock

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ProjRatCayleyEscapeBridge
