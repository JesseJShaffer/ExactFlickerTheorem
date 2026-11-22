module

public import Topologies.Domains.SignedIntegerDomains
public import Topologies.SignedCoordinateGridTopology
public import ExactSpecies.PseudoRSC_canonicalDefinitions

set_option autoImplicit false

namespace ExactFlickerTheorem.ExactSpecies.SignedPseudoRSC_AbsorberBridge

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
  (GaussInt chi4Int gauss_mul_re gauss_mul_im)
open ExactFlickerTheorem.Topologies.SignedCoordinateGridTopology
  (neg_odd_sq_mod_four_eq_three neg_coprime_six_sq_mod_6_12_24)

/-- Polarity split of rank-1 Chain-2 PseudoSquares (`PS_SQ`) across `!0`:
    - `realPosPS_SQ`: `S = (+-T, 0)` in `Z`, yielding `+T^2 > 0` (`chi_4 = +1` on odd `T`).
    - `imagNegPS_SQ`: `S = (0, +-T)` in `iZ`, yielding `-T^2 < 0` (`chi_4 = -1` on odd `T`). -/
inductive SignedPseudoSquarePolarity : Type
  | realPosPS_SQ : SignedPseudoSquarePolarity
  | imagNegPS_SQ : SignedPseudoSquarePolarity
  deriving DecidableEq, Repr

/-- `GaussInt`-lifted Canonical `RSC` decomposition `R * S^2 * C^3`:
    Typing `sAmp : GaussInt` allows Negative PseudoPrimes `-T^2` to preserve unit
    `rSpine = 1` and `cPhase = 1` (pure Model B rank 1) via `sAmp = (0, +-T)`. -/
structure GaussCanonicalRSC where
  rSpine : Int
  sAmp   : GaussInt
  cPhase : Int
  deriving DecidableEq, Repr

/-- Evaluates `R * S^2 * C^3` inside `GaussInt`. -/
def evalGaussRSC (g : GaussCanonicalRSC) : GaussInt :=
  GaussInt.mk g.rSpine 0 * (g.sAmp * g.sAmp) *
    GaussInt.mk (g.cPhase * g.cPhase * g.cPhase) 0

/-- Canonical constructor for a pure Negative PseudoPrime `-T^2` (`S = +i * T` or `-i * T`). -/
def mkNegPseudoPrimeRSC (T : Nat) (orientPos : Bool) : GaussCanonicalRSC :=
  { rSpine := 1
    sAmp   := if orientPos then GaussInt.mk 0 (T : Int) else GaussInt.mk 0 (-(T : Int))
    cPhase := 1 }

/-- Impossibility of Real-Integer Pure Square Roots for Negative PseudoPrimes:
    No `S : Int` can satisfy `1 * S^2 * 1^3 = -T^2` for `T >= 1`. -/
theorem no_real_int_pure_square_for_neg_pseudoprime (T : Nat) (hT : 1 <= T) (S : Int) :
    Ne ((1 : Int) * (S * S) * 1) (-((T * T : Nat) : Int)) := by
  have hS_nn : 0 <= S * S := mul_self_nonneg S
  have hT_pos : 0 < T := lt_of_lt_of_le Nat.zero_lt_one hT
  have hTT_pos : (0 : Int) < ((T * T : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.mul_pos hT_pos hT_pos)
  intro h_eq
  linarith

/-- Forced Imaginary `i`-Component Theorem (pure algebraic proof):
    A unit-spine `GaussCanonicalRSC` (`rSpine = 1`, `cPhase = 1`) evaluates to `-T^2` (`T >= 1`)
    if and only if its square-amplitude root `sAmp` is purely imaginary (`sAmp.re = 0`)
    with `sAmp.im^2 = T^2` (`sAmp = +-i * T`). -/
theorem neg_pseudosquare_forces_pure_imag_sAmp (g : GaussCanonicalRSC) (T : Nat)
    (hT : 1 <= T) (hR : g.rSpine = 1) (hC : g.cPhase = 1) :
    evalGaussRSC g = GaussInt.mk (-((T * T : Nat) : Int)) 0 <->
      (g.sAmp.re = 0 /\ g.sAmp.im * g.sAmp.im = ((T * T : Nat) : Int)) := by
  have hT_pos : 0 < T := lt_of_lt_of_le Nat.zero_lt_one hT
  have hTT_pos : (0 : Int) < ((T * T : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.mul_pos hT_pos hT_pos)
  apply Iff.intro
  . intro h_eval
    have h_re := congrArg GaussInt.re h_eval
    have h_im := congrArg GaussInt.im h_eval
    unfold evalGaussRSC at h_re h_im
    rw [hR, hC] at h_re h_im
    simp only [gauss_mul_re, gauss_mul_im] at h_re h_im
    have h_re_clean : g.sAmp.re * g.sAmp.re - g.sAmp.im * g.sAmp.im =
        -((T * T : Nat) : Int) := by linarith
    have h_im_clean : 2 * (g.sAmp.re * g.sAmp.im) = 0 := by linarith
    have h_prod_zero : g.sAmp.re * g.sAmp.im = 0 := by linarith
    cases mul_eq_zero.mp h_prod_zero with
    | inl h_re0 =>
      rw [h_re0] at h_re_clean
      have h_im_sq : g.sAmp.im * g.sAmp.im = ((T * T : Nat) : Int) := by linarith
      exact And.intro h_re0 h_im_sq
    | inr h_im0 =>
      rw [h_im0] at h_re_clean
      have h_nn : 0 <= g.sAmp.re * g.sAmp.re := mul_self_nonneg g.sAmp.re
      linarith
  . intro h_imag
    have h_re0 := h_imag.1
    have h_im_sq := h_imag.2
    unfold evalGaussRSC
    rw [hR, hC]
    ext
    . simp only [gauss_mul_re, gauss_mul_im]
      rw [h_re0]
      linarith
    . simp only [gauss_mul_re, gauss_mul_im]
      rw [h_re0]
      ring

theorem mkNegPseudoPrimeRSC_eval (T : Nat) (orientPos : Bool) :
    evalGaussRSC (mkNegPseudoPrimeRSC T orientPos) =
      GaussInt.mk (-((T * T : Nat) : Int)) 0 := by
  unfold evalGaussRSC mkNegPseudoPrimeRSC
  cases orientPos
  . ext <;> (simp only [gauss_mul_re, gauss_mul_im]; push_cast; ring)
  . ext <;> (simp only [gauss_mul_re, gauss_mul_im]; push_cast; ring)

/-- Prime-Like Quadratic Irreducibility over `Z`:
    Whereas `X^2 - (+T^2) = (X - T)(X + T)` splits over `Z`, `X^2 - (-T^2) = X^2 + T^2`
    has zero roots in `Z` for every `T >= 1`. -/
theorem neg_pseudosquare_poly_no_int_root (T : Nat) (hT : 1 <= T) (X : Int) :
    Ne (X * X - (-((T * T : Nat) : Int))) 0 := by
  have hX_nn : 0 <= X * X := mul_self_nonneg X
  have hT_pos : 0 < T := lt_of_lt_of_le Nat.zero_lt_one hT
  have hTT_pos : (0 : Int) < ((T * T : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.mul_pos hT_pos hT_pos)
  intro h_zero
  linarith

/-- Prime-Like Same-Ray Indivisibility:
    No negative integer `x < 0` (including `-p^2`) can factor into two integers `u * v`
    lying on the same side of `!0`. -/
theorem neg_int_not_same_sign_product {x u v : Int} (hx : x < 0) (h_fac : u * v = x) :
    Not ((0 < u /\ 0 < v) \/ (u < 0 /\ v < 0)) := by
  intro h_same
  cases h_same with
  | inl h_pos =>
    have hp : 0 < u * v := mul_pos h_pos.1 h_pos.2
    linarith
  | inr h_neg =>
    have hp : 0 < u * v := mul_pos_of_neg_of_neg h_neg.1 h_neg.2
    linarith

/-- `chi_4` Dipole Restoration Law:
    Positive odd PseudoSquares `+((2k+1)^2)` are frozen at `chi_4 = +1`, whereas
    Negative odd PseudoPrimes `-((2k+1)^2)` restore the missing `chi_4 = -1` channel
    and cancel unweighted dipole bias (`chi_4(+T^2) + chi_4(-T^2) = 0`). -/
theorem neg_pseudosquare_restores_chi4_minus_one (k : Nat) :
    chi4Int (-(((2 * k + 1) * (2 * k + 1) : Nat) : Int)) = -1 /\
    chi4Int (((2 * k + 1) * (2 * k + 1) : Nat) : Int) = 1 /\
    chi4Int (((2 * k + 1) * (2 * k + 1) : Nat) : Int) +
      chi4Int (-(((2 * k + 1) * (2 * k + 1) : Nat) : Int)) = 0 := by
  have h_pos_expand4 : (((2 * k + 1) * (2 * k + 1) : Nat) : Int) =
      1 + ((k * (k + 1) : Nat) : Int) * 4 := by
    push_cast
    ring
  have h_pos_expand2 : (((2 * k + 1) * (2 * k + 1) : Nat) : Int) =
      1 + ((2 * k * k + 2 * k : Nat) : Int) * 2 := by
    push_cast
    ring
  have h_pos_mod4 : (((2 * k + 1) * (2 * k + 1) : Nat) : Int) % 4 = 1 := by
    rw [h_pos_expand4, Int.add_mul_emod_self_right]
    norm_num
  have h_pos_mod2 : (((2 * k + 1) * (2 * k + 1) : Nat) : Int) % 2 = 1 := by
    rw [h_pos_expand2, Int.add_mul_emod_self_right]
    norm_num
  have h_neg_mod4 : (-(((2 * k + 1) * (2 * k + 1) : Nat) : Int)) % 4 = 3 :=
    neg_odd_sq_mod_four_eq_three k
  have h_pos_chi : chi4Int (((2 * k + 1) * (2 * k + 1) : Nat) : Int) = 1 := by
    unfold chi4Int
    rw [h_pos_mod2, h_pos_mod4]
    norm_num
  have h_neg_mod2 : (-(((2 * k + 1) * (2 * k + 1) : Nat) : Int)) % 2 = 1 := by
    have h_neg_expand2 : -(((2 * k + 1) * (2 * k + 1) : Nat) : Int) =
        1 + (-((2 * k * k + 2 * k : Nat) : Int) - 1) * 2 := by
      push_cast
      ring
    rw [h_neg_expand2, Int.add_mul_emod_self_right]
    norm_num
  have h_neg_chi : chi4Int (-(((2 * k + 1) * (2 * k + 1) : Nat) : Int)) = -1 := by
    unfold chi4Int
    rw [h_neg_mod2, h_neg_mod4]
    norm_num
  exact And.intro h_neg_chi (And.intro h_pos_chi (by rw [h_pos_chi, h_neg_chi]; norm_num))

/-- Mod-12 Rail Split (`R1` vs. `R11`) for Rough PseudoSquares (`gcd(T, 6) = 1`):
    Positive rough squares `+T^2` are locked to `1 mod 12` (`R1`), whereas `!0`-reflected
    Negative PseudoPrimes `-T^2` unlock `11 mod 12` (`R11`). -/
theorem rough_pseudosquare_mod12_rail_split (T : Nat)
    (h2 : Ne (T % 2) 0) (h3 : Ne (T % 3) 0) :
    (((T * T : Nat) : Int)) % 12 = 1 /\
    (-((T * T : Nat) : Int)) % 12 = 11 := by
  have h11 : (-((T * T : Nat) : Int)) % 12 = 11 :=
    (neg_coprime_six_sq_mod_6_12_24 h2 h3).2.1
  have h_div : 12 * ((-((T * T : Nat) : Int)) / 12) + (-((T * T : Nat) : Int)) % 12 =
      -((T * T : Nat) : Int) := Int.mul_ediv_add_emod (-((T * T : Nat) : Int)) 12
  rw [h11] at h_div
  have h_pos : (((T * T : Nat) : Int)) =
      1 + (-((-((T * T : Nat) : Int)) / 12) - 1) * 12 := by linarith
  refine And.intro ?_ h11
  rw [h_pos, Int.add_mul_emod_self_right]
  norm_num

end

#print axioms no_real_int_pure_square_for_neg_pseudoprime
#print axioms neg_pseudosquare_forces_pure_imag_sAmp
#print axioms mkNegPseudoPrimeRSC_eval
#print axioms neg_pseudosquare_poly_no_int_root
#print axioms neg_int_not_same_sign_product
#print axioms neg_pseudosquare_restores_chi4_minus_one
#print axioms rough_pseudosquare_mod12_rail_split

end ExactFlickerTheorem.ExactSpecies.SignedPseudoRSC_AbsorberBridge
