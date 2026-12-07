module

public import Topologies.CoordinateGridTopology
public import Topologies.ArithmeticTopologies

set_option autoImplicit false

namespace ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard

@[expose] public section

/-- **`GUARD-44` Mandatory Coordinate-Complete Wave-Shear Quotient Witness:**
    Connects anchor grid `(A, t_wave, r_slot)` and `ModularProcession` `(u_cof, rem) = qrEncode n d`
    so bare 1D `n ≡ r (mod d)` congruences never appear without their physical quotient `u_cof`. -/
structure WaveShearQuotientWitness where
  A : ℕ
  t_wave : ℕ
  r_slot : ℕ
  d : ℕ
  u_cof : ℕ
  rem : ℕ
  hA : 1 ≤ A
  hd : 1 ≤ d
  hr_lt : r_slot < A
  hrem_lt : rem < d
  h_grid_eq : A * t_wave + r_slot = d * u_cof + rem

def WaveShearQuotientWitness.cardinal (W : WaveShearQuotientWitness) : ℕ :=
  W.A * W.t_wave + W.r_slot

def WaveShearQuotientWitness.isZeroFiberHit (W : WaveShearQuotientWitness) : Prop :=
  W.rem = 0 ∧ W.cardinal = W.d * W.u_cof

theorem mkWaveShearQuotientWitness (A : ℕ) (hA : 1 ≤ A) (d : ℕ) (hd : 1 ≤ d) (n : ℕ) :
    ∃ W : WaveShearQuotientWitness,
      W.A = A ∧ W.d = d ∧ W.cardinal = n ∧
      (W.u_cof, W.rem) = ModularTopologies.qrEncode n d := by
  refine ⟨{
    A := A
    t_wave := n / A
    r_slot := n % A
    d := d
    u_cof := n / d
    rem := n % d
    hA := hA
    hd := hd
    hr_lt := Nat.mod_lt n hA
    hrem_lt := Nat.mod_lt n hd
    h_grid_eq := (Nat.div_add_mod n A).trans (Nat.div_add_mod n d).symm
  }, rfl, rfl, Nat.div_add_mod n A, rfl⟩

theorem zeroFiberHit_iff_dvd (W : WaveShearQuotientWitness) :
    W.isZeroFiberHit ↔ W.d ∣ W.cardinal := by
  unfold WaveShearQuotientWitness.isZeroFiberHit WaveShearQuotientWitness.cardinal
  constructor
  · rintro ⟨_, hcard⟩
    exact ⟨W.u_cof, hcard⟩
  · intro hdvd
    have hmod : (W.d * W.u_cof + W.rem) % W.d = 0 := by
      rw [← W.h_grid_eq]
      exact Nat.mod_eq_zero_of_dvd hdvd
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt W.hrem_lt] at hmod
    refine ⟨hmod, ?_⟩
    rw [W.h_grid_eq, hmod, add_zero]

theorem waveShear_quotient_carry_identity {A t_d u_d t_u u_Q : ℕ} (hA : 1 ≤ A) :
    let d := A * t_d + u_d
    let u := A * t_u + u_Q
    ModularTopologies.qrEncode (d * u) A =
      (A * t_d * t_u + t_d * u_Q + u_d * t_u + (u_d * u_Q) / A, (u_d * u_Q) % A) := by
  dsimp only
  unfold ModularTopologies.qrEncode
  have hexp :
      (A * t_d + u_d) * (A * t_u + u_Q) =
        u_d * u_Q + (A * t_d * t_u + t_d * u_Q + u_d * t_u) * A := by ring
  rw [hexp, Nat.add_mul_div_right _ _ hA, Nat.add_mul_mod_self_right]
  exact Prod.ext (by ring) rfl

end

end ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
