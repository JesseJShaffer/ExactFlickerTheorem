module

public import Goldbach.Research.CubicRSC.NestingDollRSC
public import ExactSpecies.RSC_canonicalDefinitions
public import Topologies.CoordinateGridTopology
public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.Park01Legendre942

@[expose] public section

open Finset CubicRSCTrapezoidGrammar ExactSpecies.RSC_canonicalDefinitions
open Topologies.CoordinateGridTopology Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard

def NatFull (k n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ^ k ∣ n
def NatPowerful (n : ℕ) : Prop := NatFull 2 n

instance instNatPowerful : DecidablePred NatPowerful := fun n => by
  unfold NatPowerful NatFull
  infer_instance

variable {n S C p : ℕ}

theorem powerful_strike (h : NatPowerful n) (hp : p.Prime) (hd : p ∣ n) :
    p^2 ∣ n := by
  rcases eq_or_ne n 0 with rfl|hn
  · exact dvd_zero _
  exact h p (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩)

theorem powerful_doll (S C : ℕ) : NatPowerful (S^2*C^3) := by
  intro p hp
  obtain ⟨h,d,_⟩ := Nat.mem_primeFactors.mp hp
  rcases h.dvd_mul.mp d with a|a
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (h.dvd_of_dvd_pow a) 2) _
  · exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd (h.dvd_of_dvd_pow a) 2).trans
      (pow_dvd_pow C (by norm_num : 2 ≤ 3))) _

/-- The coprime linear part of the canonical RSC packet can have no source. -/
theorem canonical_linear_eq_one (hn : 1 ≤ n) (h : NatPowerful n)
    (D : CanonicalRSC n) : D.R = 1 := by
  by_contra ne
  have hp := Nat.minFac_prime ne
  have hd := Nat.minFac_dvd D.R
  have hc : Nat.Coprime (D.R.minFac^2) (D.S^2*D.C^3) := by
    apply Nat.Coprime.pow_left
    refine ((D.hR_SC_cop.coprime_dvd_left hd).pow_right 3).coprime_dvd_right ?_
    rw [mul_pow]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ (by norm_num)) dvd_rfl
  have dn : D.R ∣ n := ⟨D.S^2*D.C^3,by rw [← mul_assoc,D.h_eq]⟩
  have hs := h D.R.minFac (Nat.mem_primeFactors.mpr ⟨hp,hd.trans dn,by linarith⟩)
  have h' : D.R.minFac^2 ∣ D.R*(D.S^2*D.C^3) := by rw [← mul_assoc,D.h_eq]; exact hs
  exact Nat.squarefree_iff_prime_squarefree.mp D.hR_sqf _ hp (by
    rw [← sq]; exact hc.dvd_of_dvd_mul_right h')

theorem powerful_iff_nestingDoll_r1 (hn : 1 ≤ n) :
    NatPowerful n ↔ ∃ S C : ℕ, 1 ≤ S ∧ 1 ≤ C ∧ Squarefree C ∧ n = S^2*C^3 := by
  constructor
  · intro h
    let D := canonicalRSCOf hn
    have e := D.h_eq
    rw [canonical_linear_eq_one hn h D,one_mul] at e
    have a : 0 < D.S := Nat.pos_of_ne_zero (by
      intro t; simp [t] at e; linarith)
    exact ⟨D.S,D.C,a,Nat.pos_of_ne_zero D.hC_sqf.ne_zero,D.hC_sqf,e.symm⟩
  · rintro ⟨a,b,_,_,_,rfl⟩
    exact powerful_doll _ _

theorem doll_valuation {a b : ℕ} (ha : 1 ≤ a) (hb : Squarefree b) (p : ℕ) :
    (a^2*b^3).factorization p = 2*a.factorization p + 3*b.factorization p := by
  rw [Nat.factorization_mul (pow_ne_zero _ (by linarith)) (pow_ne_zero _ hb.ne_zero),
    Nat.factorization_pow,Nat.factorization_pow]
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]

theorem powerful_cube_core_unique {S₁ S₂ C₁ C₂ : ℕ} (h1 : 1 ≤ S₁) (h2 : 1 ≤ S₂)
    (c1 : Squarefree C₁) (c2 : Squarefree C₂) (e : S₁^2*C₁^3 = S₂^2*C₂^3) :
    C₁ = C₂ ∧ S₁ = S₂ := by
  have v (p : ℕ) := (doll_valuation h1 c1 p).symm.trans
    ((congrArg (fun x : ℕ => x.factorization p) e).trans (doll_valuation h2 c2 p))
  have k (p : ℕ) : C₁.factorization p = C₂.factorization p := by
    have b1 := (Nat.squarefree_iff_factorization_le_one c1.ne_zero).mp c1 p
    have b2 := (Nat.squarefree_iff_factorization_le_one c2.ne_zero).mp c2 p
    have j (x y : ℕ) (hy : y ≤ 1) : (2*x+3*y)%2 = y := by
      rw [show 2*x+3*y = y+2*(x+y) by ring,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by linarith)]
    exact (j _ _ b1).symm.trans ((congrArg (· % 2) (v p)).trans (j _ _ b2))
  refine ⟨Nat.eq_of_factorization_eq c1.ne_zero c2.ne_zero k,
    Nat.eq_of_factorization_eq (by linarith) (by linarith) fun p => ?_⟩
  linarith [v p,k p]

theorem unit_mod24_cube_eq_self (hC : Nat.Coprime C 6) : C^3 ≡ C [MOD 24] := by
  have h : C*C ≡ 1 [MOD 24] :=
    LimitsAndBounds.PrimeGaps.Klein4PrimeSubfamilyQuadraticImmunity.mod24_exclusive_one_square_lock C hC
  simpa [pow_succ] using h.mul_right C

theorem doll_displacement (hS : 1 ≤ S) (C : ℕ) :
    C^3 + C^3*(S^2-1) = S^2*C^3 := by
  simpa using nestingDoll_telescope (C := C) (show 1 ≤ 1 by norm_num) hS

theorem doll_lock (hS : 1 ≤ S) (hs : Nat.Coprime S 6) (C : ℕ) :
    24*C^3 ∣ S^2*C^3-C^3 := by
  rw [← doll_displacement hS,Nat.add_sub_cancel_left]
  exact doll2_mod24_cube_lock hs

theorem park01_symmetric_prime_bridge_mod24 (hS : 1 ≤ S) (_hc : 1 ≤ C)
    (hs : Nat.Coprime S 6) :
    24*C^3 ∣ S^2*C^3-C^3 ∧ S^2*C^3 ≡ C^3 [MOD 24*C^3] ∧
    ∀ p₁ p₂ : ℕ, p₁+p₂ = 2*(S^2*C^3) →
      48*C^3 ∣ p₁+p₂-2*C^3 ∧ p₁+p₂ ≡ 2*C^3 [MOD 24*C^3] := by
  have a := doll_lock hS hs C
  have t : C^3 ≤ S^2*C^3 := by rw [← doll_displacement hS]; exact Nat.le_add_right _ _
  have m := ((Nat.modEq_iff_dvd' t).mpr a).symm
  refine ⟨a,m,fun p₁ p₂ e => ?_⟩
  rw [e,← Nat.mul_sub_left_distrib,show 48*C^3 = 2*(24*C^3) by ring]
  exact ⟨Nat.mul_dvd_mul_left 2 a,m.mul_left 2⟩

/-- The original physical address is the cube slot on its own 24-fold anchor.
The quotient is taken against the cube, independently of the wave index. -/
theorem placed_doll_lock (hS : 1 ≤ S) (hC : 1 ≤ C) (hs : Nat.Coprime S 6) :
    ∃ w : WaveShearQuotientWitness, w.A = 24*C^3 ∧ w.d = C^3 ∧
      w.r_slot = C^3 ∧ w.u_cof = S^2 ∧ w.isZeroFiberHit ∧ w.cardinal = S^2*C^3 := by
  have hc := Nat.one_le_pow 3 C hC
  have ha : 1 ≤ 24*C^3 := by linarith
  let g := toGridCoord _ ha (S^2*C^3)
  have ep : 24*C^3*g.t_wave+g.r_slot = S^2*C^3 := ofGridCoord_toGridCoord ha _
  have sl : g.r_slot = C^3 := by
    change (S^2*C^3)%(24*C^3) = C^3
    exact Eq.trans (park01_symmetric_prime_bridge_mod24 hS hC hs).2.1
      (Nat.mod_eq_of_lt (by linarith))
  let w : WaveShearQuotientWitness :=
    ⟨24*C^3,g.t_wave,g.r_slot,C^3,S^2,0,ha,hc,g.h_slot_lt,hc,by rw [ep,mul_comm (C^3),add_zero]⟩
  exact ⟨w,rfl,rfl,sl,rfl,⟨rfl,ep.trans (mul_comm _ _)⟩,ep⟩

theorem twin_doll_nontrivial (h : 3 < p) (hl : p.Prime) (hr : (p+2).Prime)
    (e : p+1 = S^2*C^3) : S ≠ 1 ∧ C ≠ 1 := by
  constructor
  · intro u; exact twin_center_ne_pure_cube h hl hr (by simpa [u] using e : p+1 = C^3)
  · intro u; exact twin_center_ne_pure_square h hl hr (by simpa [u] using e : p+1 = S^2)

/-- An exhaustive smaller-coordinate search, including the unit on either axis.
No factorization of the full target is needed. -/
theorem powerful_iff_fifth_axis (hn : 1 ≤ n) :
    NatPowerful n ↔ ∃ d : ℕ, 1 ≤ d ∧ d^5 ≤ n ∧
      ∃ u : ℕ, n = d^2*u^3 ∨ n = u^2*d^3 := by
  constructor
  · intro hp
    obtain ⟨s,c,hs,hc,_,he⟩ := (powerful_iff_nestingDoll_r1 hn).mp hp
    have bound : min s c ^ 5 ≤ n := by
      rw [he,show min s c ^ 5 = min s c ^ 2 * min s c ^ 3 by ring]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (min_le_left s c) _)
        (Nat.pow_le_pow_left (min_le_right s c) _)
    refine ⟨min s c,le_min hs hc,bound,?_⟩
    rcases le_total s c with h|h
    · rw [min_eq_left h]; exact ⟨c,Or.inl he⟩
    · rw [min_eq_right h]; exact ⟨s,Or.inr he⟩
  · rintro ⟨d,_,_,u,h|h⟩ <;> rw [h] <;> exact powerful_doll _ _

/-- On the canonical (squarefree) cores the exact domain is all odd cores. -/
theorem squarefree_cube_mod24_iff (sf : Squarefree C) :
    C^3 ≡ C [MOD 24] ↔ C%2 = 1 := by
  constructor
  · intro he
    rcases Nat.mod_two_eq_zero_or_one C with even|odd
    · have eq := Nat.ModEq.of_dvd (by norm_num : 8 ∣ 24) he
      have u : 8 ∣ C^3 := pow_dvd_pow_of_dvd (Nat.dvd_of_mod_eq_zero even) 3
      have d : 8 ∣ C := Nat.dvd_of_mod_eq_zero (Eq.trans eq.symm (Nat.mod_eq_zero_of_dvd u))
      exact False.elim ((Nat.squarefree_iff_prime_squarefree.mp sf 2 Nat.prime_two)
        (dvd_trans (by norm_num : 2*2 ∣ 8) d))
    exact odd
  · intro odd
    apply (Nat.modEq_and_modEq_iff_modEq_mul (by rfl : Nat.Coprime 8 3)).mp
    constructor
    · have h := (Nat.mod_mod_of_dvd C (by norm_num : 2 ∣ 8)).trans odd
      have l := Nat.mod_lt C (by norm_num : 0 < 8)
      change C^3%8 = C%8
      rw [Nat.pow_mod]
      generalize C%8 = x at *
      interval_cases x <;> norm_num at h <;> rfl
    · have l := Nat.mod_lt C (by norm_num : 0 < 3)
      change C^3%3 = C%3
      rw [Nat.pow_mod]
      generalize C%3 = x at *
      interval_cases x <;> rfl

end
end ExactFlickerTheorem.Research.Park01Legendre942
