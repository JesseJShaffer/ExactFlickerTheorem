module

public import Topologies.GeometricTopologies
public import LimitsAndBounds.GPFownershipRules

set_option autoImplicit false
set_option linter.dupNamespace false

namespace ExactFlickerTheorem.Operations.ReciprocityRules.ReciprocityRules

@[expose] public section

/-- Anchor-decomposed Quotient-Cofactor Reciprocity carry `c(A, u_d, u_Q) = (u_d * u_Q) / A`. -/
def reciprocityCarry (A u_d u_Q : ℕ) : ℕ := (u_d * u_Q) / A

/-- Exact wave index `t_zero` at which divisor `d = A * t_d + u_d` and cofactor `u = A * t_u + u_Q` collide (`d * u`). -/
def zeroFiberWaveIndex (A t_d u_d t_u u_Q : ℕ) : ℕ :=
  A * t_d * t_u + t_d * u_Q + u_d * t_u + reciprocityCarry A u_d u_Q

theorem quotient_cofactor_reciprocity_symm (A t_d u_d t_u u_Q : ℕ) :
    zeroFiberWaveIndex A t_d u_d t_u u_Q = zeroFiberWaveIndex A t_u u_Q t_d u_d := by
  unfold zeroFiberWaveIndex reciprocityCarry
  rw [mul_comm u_d u_Q]
  ring

theorem quotient_cofactor_wave_reconstruct {A t_d u_d t_u u_Q : ℕ} (hA : 1 ≤ A) :
    let d := A * t_d + u_d
    let u := A * t_u + u_Q
    A * zeroFiberWaveIndex A t_d u_d t_u u_Q + (u_d * u_Q) % A = d * u := by
  have _ := hA
  dsimp only
  unfold zeroFiberWaveIndex reciprocityCarry
  calc
    A * (A * t_d * t_u + t_d * u_Q + u_d * t_u + u_d * u_Q / A) + u_d * u_Q % A
        = A * (A * t_d * t_u + t_d * u_Q + u_d * t_u) +
            (A * (u_d * u_Q / A) + u_d * u_Q % A) := by ring
    _ = A * (A * t_d * t_u + t_d * u_Q + u_d * t_u) + u_d * u_Q := by
          rw [Nat.div_add_mod]
    _ = (A * t_d + u_d) * (A * t_u + u_Q) := by ring

/-- **Square-Root `QRCoordinate` Exchange, Fixed-Point Dichotomy & Semiprime Shear Reflection (`SquareRootReciprocityAndShearWaveMap`):** -/
theorem sqrt_qrEncode_reciprocity_and_semiprime_shear
    {N d q r p k : ℕ} (hd : 0 < d) (hq : Nat.Prime q) (hr : Nat.Prime r) (hqr : q ≤ r)
    (hp : Nat.Prime p) (hk2 : 2 ≤ k) (hkp : k < p) :
    (d * d ≤ N → d ≤ N / d ∧ Topologies.ModularTopologies.qrEncode N (N / d) = (d, N % d)) ∧
    ((Topologies.ModularTopologies.qrEncode N d = (d, 0)) ↔ d * d = N) ∧
    ((Topologies.ModularTopologies.qrEncode N d).1 = d ↔ d * d ≤ N ∧ N < (d + 1) * d) ∧
    (Topologies.ModularTopologies.qrEncode (q * r) q = (r, 0) ∧
     Topologies.ModularTopologies.qrEncode (q * r) r = (q, 0)) ∧
    ((k * p).minFac = k.minFac ∧ (k * p).minFac < p) := by
  have _ := hqr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hdd
    set Q := N / d
    have hdQ : d ≤ Q := (Nat.le_div_iff_mul_le hd).mpr hdd
    have hQ_pos : 0 < Q := lt_of_lt_of_le hd hdQ
    have hr_lt_Q : N % d < Q := lt_of_lt_of_le (Nat.mod_lt N hd) hdQ
    have hdm : N = N % d + d * Q := by
      have h := Nat.div_add_mod N d; change d * Q + N % d = N at h; linarith
    refine ⟨hdQ, ?_⟩
    change (N / Q, N % Q) = (d, N % d)
    refine Prod.ext ?_ ?_
    · conv_lhs => rw [hdm]
      rw [Nat.add_mul_div_right _ _ hQ_pos, Nat.div_eq_zero_iff.mpr (Or.inr hr_lt_Q), zero_add]
    · conv_lhs => rw [hdm]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt_Q]
  · unfold Topologies.ModularTopologies.qrEncode
    constructor
    · intro h
      have hdiv : N / d = d := congrArg Prod.fst h
      have hmod : N % d = 0 := congrArg Prod.snd h
      have hdm := Nat.div_add_mod N d
      rw [hdiv, hmod, add_zero] at hdm
      exact hdm
    · intro h
      rw [← h]
      exact Prod.ext (Nat.mul_div_right d hd) (Nat.mul_mod_right d d)
  · unfold Topologies.ModularTopologies.qrEncode
    dsimp only
    constructor
    · intro hdiv
      have hdm := Nat.div_add_mod N d
      have hlt : N % d < d := Nat.mod_lt N hd
      rw [hdiv] at hdm
      refine ⟨Nat.le.intro hdm, ?_⟩
      have hexp : (d + 1) * d = d * d + d := by ring
      linarith
    · rintro ⟨hlo, hhi⟩
      have hge : d ≤ N / d := (Nat.le_div_iff_mul_le hd).mpr hlo
      have hlt : N / d < d + 1 := (Nat.div_lt_iff_lt_mul hd).mpr hhi
      linarith
  · unfold Topologies.ModularTopologies.qrEncode
    refine ⟨Prod.ext (Nat.mul_div_right r hq.pos) (Nat.mul_mod_right q r), ?_⟩
    rw [mul_comm q r]
    exact Prod.ext (Nat.mul_div_right q hr.pos) (Nat.mul_mod_right r q)
  · have hkm_pr : Nat.Prime k.minFac := Nat.minFac_prime (by linarith)
    have hkm_le_k : k.minFac ≤ k := Nat.minFac_le (by linarith)
    have hkm_lt_p : k.minFac < p := lt_of_le_of_lt hkm_le_k hkp
    have hk_pos : 0 < k := by linarith
    have hkp_ge2 : 2 ≤ k * p := by nlinarith [hp.two_le]
    have hm_le : (k * p).minFac ≤ k.minFac :=
      Nat.minFac_le_of_dvd hkm_pr.two_le (dvd_mul_of_dvd_left (Nat.minFac_dvd k) p)
    have hm_pr : Nat.Prime (k * p).minFac := Nat.minFac_prime (by linarith)
    have hm_ge : k.minFac ≤ (k * p).minFac := by
      rcases hm_pr.dvd_mul.mp (Nat.minFac_dvd (k * p)) with hdk | hdp
      · exact Nat.minFac_le_of_dvd hm_pr.two_le hdk
      · exfalso
        rcases hp.eq_one_or_self_of_dvd _ hdp with h1 | hp_eq
        · linarith [hm_pr.two_le]
        · linarith
    have heq : (k * p).minFac = k.minFac := le_antisymm hm_le hm_ge
    exact ⟨heq, heq ▸ hkm_lt_p⟩

end

end ExactFlickerTheorem.Operations.ReciprocityRules.ReciprocityRules
