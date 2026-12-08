module

public import FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse
public import FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse

set_option autoImplicit false

namespace ExactFlickerTheorem.FlickerWaveform.VariableAnchor

@[expose] public section

/-- Anchor refinement morphism `A₁ ∣ A₂` (`A₂ = κ * A₁`, `κ ≥ 1`) transporting `(t₂, r₂)` to `(κ * t₂ + r₂ / A₁, r₂ % A₁)`. -/
structure AnchorRefinement (A₁ A₂ : ℕ) where
  kappa : ℕ
  hA₁ : 1 ≤ A₁
  h_kappa : 1 ≤ kappa
  h_mul : kappa * A₁ = A₂

/-- **`P(n+1)` Version 14 (`S1ML-EQ-164` / `CR-RAT-10` Six-Wave & Generalized Joint-Modulus Return):**
    `T(A; q) = lcm(4 / gcd(4, A), 9 / gcd(9, A), q)` synchronizing `(mod 4, mod 9, mod q)` across Wave Segments! -/
def jointModulusWaveReturn (A q : ℕ) : ℕ :=
  Nat.lcm (Nat.lcm (4 / Nat.gcd 4 A) (9 / Nat.gcd 9 A)) q

theorem variableAnchor_grid_transport {A₁ A₂ : ℕ} (R : AnchorRefinement A₁ A₂) (n : ℕ) :
    n / A₁ = R.kappa * (n / A₂) + (n % A₂) / A₁ ∧
    n % A₁ = (n % A₂) % A₁ := by
  have hA₁_pos : 0 < A₁ := R.hA₁
  have hmul_eq : R.kappa * A₁ = A₂ := R.h_mul
  have hdvd : A₁ ∣ A₂ := ⟨R.kappa, by rw [mul_comm, hmul_eq]⟩
  refine ⟨?_, (Nat.mod_mod_of_dvd n hdvd).symm⟩
  have hdm : A₂ * (n / A₂) + n % A₂ = n := Nat.div_add_mod n A₂
  conv_lhs => rw [← hdm]
  have hmul : A₂ * (n / A₂) = (R.kappa * (n / A₂)) * A₁ := by
    calc
      A₂ * (n / A₂) = (R.kappa * A₁) * (n / A₂) := congrArg (· * (n / A₂)) hmul_eq.symm
      _ = (R.kappa * (n / A₂)) * A₁ := by ring
  rw [hmul, Nat.add_comm _ (n % A₂), Nat.add_mul_div_right _ _ hA₁_pos, add_comm]

theorem primorial_to_squareorial_refinement (N : ℕ) :
    ∃ R : AnchorRefinement
      (FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N)
      (SquariorialCuborial_Anchor_Lighthouse.squareorialLighthouse N),
      R.kappa = FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N := by
  have hpos : 1 ≤ FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N :=
    PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo_pos N
  exact ⟨{
    kappa := FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N
    hA₁ := hpos
    h_kappa := hpos
    h_mul := by unfold SquariorialCuborial_Anchor_Lighthouse.squareorialLighthouse; ring
  }, rfl⟩

theorem squareorial_to_cuborial_refinement (N : ℕ) :
    ∃ R : AnchorRefinement
      (SquariorialCuborial_Anchor_Lighthouse.squareorialLighthouse N)
      (SquariorialCuborial_Anchor_Lighthouse.cuborialLighthouse N),
      R.kappa = FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N := by
  have hpos : 1 ≤ FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N :=
    PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo_pos N
  have hsq_pos : 1 ≤ SquariorialCuborial_Anchor_Lighthouse.squareorialLighthouse N := by
    unfold SquariorialCuborial_Anchor_Lighthouse.squareorialLighthouse
    exact Nat.one_le_pow 2 _ hpos
  exact ⟨{
    kappa := FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N
    hA₁ := hsq_pos
    h_kappa := hpos
    h_mul := by
      unfold SquariorialCuborial_Anchor_Lighthouse.squareorialLighthouse
        SquariorialCuborial_Anchor_Lighthouse.cuborialLighthouse
      ring
  }, rfl⟩

private theorem m_dvd_div_gcd_mul (m A : ℕ) : m ∣ (m / Nat.gcd m A) * A := by
  obtain ⟨kA, hkA⟩ : Nat.gcd m A ∣ A := Nat.gcd_dvd_right m A
  have hm_eq : (m / Nat.gcd m A) * Nat.gcd m A = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m A)
  refine ⟨kA, ?_⟩
  calc
    (m / Nat.gcd m A) * A = (m / Nat.gcd m A) * (Nat.gcd m A * kA) := by rw [← hkA]
    _ = ((m / Nat.gcd m A) * Nat.gcd m A) * kA := by ring
    _ = m * kA := by rw [hm_eq]

/-- **`P(n+1)` Version 14 (`S1ML-EQ-164`) Joint-Modulus Return Invariance & Primorial (`6q`) vs. Factorial (`21`, `11`) Specializations:** -/
theorem jointModulusWaveReturn_invariance_and_specializations {A W q X u : ℕ}
    (hq3 : 3 < q) (hq : Nat.Prime q) (hW_mod4 : W % 4 = 2) (hW_3 : 3 ∣ W ∧ ¬ (9 ∣ W)) :
    let T := jointModulusWaveReturn A q
    (((X + T) * A + u) % 4 = (X * A + u) % 4 ∧
     ((X + T) * A + u) % 9 = (X * A + u) % 9 ∧
     ((X + T) * A + u) % q = (X * A + u) % q) ∧
    jointModulusWaveReturn W q = 6 * q ∧
    jointModulusWaveReturn 120 7 = 21 ∧
    jointModulusWaveReturn 5040 11 = 11 := by
  dsimp only
  set T := jointModulusWaveReturn A q
  have hdvd4 : 4 ∣ T * A :=
    dvd_trans (m_dvd_div_gcd_mul 4 A)
      (Nat.mul_dvd_mul_right (dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ q)) A)
  have hdvd9 : 9 ∣ T * A :=
    dvd_trans (m_dvd_div_gcd_mul 9 A)
      (Nat.mul_dvd_mul_right (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_left _ q)) A)
  have hdvdq : q ∣ T * A := dvd_mul_of_dvd_left (Nat.dvd_lcm_right _ q) A
  have hmod_inv : ∀ m : ℕ, m ∣ T * A → ((X + T) * A + u) % m = (X * A + u) % m := by
    intro m ⟨k, hk⟩
    have hexp : (X + T) * A + u = (X * A + u) + k * m := by
      calc
        (X + T) * A + u = (X * A + u) + T * A := by ring
        _ = (X * A + u) + k * m := by rw [hk, mul_comm m k]
    rw [hexp, Nat.add_mul_mod_self_right]
  have hW_ret : jointModulusWaveReturn W q = 6 * q := by
    unfold jointModulusWaveReturn
    have hgcd4 : Nat.gcd 4 W = 2 := by rw [Nat.gcd_rec 4 W, hW_mod4]; rfl
    have hgcd9 : Nat.gcd 9 W = 3 := by
      have h3_dvd : 3 ∣ Nat.gcd 9 W := Nat.dvd_gcd (by norm_num) hW_3.1
      have h_dvd9 : Nat.gcd 9 W ∣ 9 := Nat.gcd_dvd_left 9 W
      obtain ⟨c, hc⟩ := h3_dvd
      have hc_le : c ≤ 3 := by
        have hle9 : 3 * c ≤ 9 := hc ▸ Nat.le_of_dvd (by norm_num) h_dvd9
        linarith
      rcases hc_eq : c with _ | _ | _ | _ | k
      · rw [hc_eq, mul_zero] at hc
        linarith [Nat.gcd_pos_of_pos_left W (by norm_num : 0 < 9)]
      · rw [hc_eq] at hc; exact hc
      · rw [hc_eq] at hc; rw [hc] at h_dvd9; norm_num at h_dvd9
      · rw [hc_eq] at hc
        have h9 : Nat.gcd 9 W = 9 := by linarith
        exact absurd (h9 ▸ Nat.gcd_dvd_right 9 W) hW_3.2
      · rw [hc_eq] at hc_le; linarith
    rw [hgcd4, hgcd9]
    have hlcm6 : Nat.lcm (4 / 2) (9 / 3) = 6 := rfl
    rw [hlcm6]
    have hnot6 : ¬ (q ∣ 6) := by
      intro hdvd
      have hle6 : q ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
      have h5 : q = 5 := by
        rcases hq_eq : q with _ | _ | _ | _ | _ | _ | _ | k
        · linarith
        · linarith
        · linarith
        · linarith
        · exfalso; rw [hq_eq] at hq; norm_num at hq
        · rfl
        · exfalso; rw [hq_eq] at hq; norm_num at hq
        · linarith
      rw [h5] at hdvd; norm_num at hdvd
    exact ((hq.coprime_iff_not_dvd.mpr hnot6).symm).lcm_eq_mul
  exact ⟨⟨hmod_inv 4 hdvd4, hmod_inv 9 hdvd9, hmod_inv q hdvdq⟩, hW_ret, rfl, rfl⟩

/-- `Step228`: Anchor refinement `A ↦ p * A` partitions any filtered phase window across `j ∈ range p` without losing a single witness. -/
theorem anchor_refinement_phase_window_partition {A p a : ℕ}
    (S : Finset ℕ) (hA : 0 < A) (hp : 0 < p) (ha : a < A) :
    (S.filter (fun n => n % A = a)).card =
      ∑ j ∈ Finset.range p, (S.filter (fun n => n % (p * A) = j * A + a)).card := by
  let W := S.filter (fun n => n % A = a)
  calc
    W.card = ∑ j ∈ Finset.range p, (W.filter (fun n => (n % (p * A)) / A = j)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro n _
      exact Finset.mem_range.mpr
        ((Nat.div_lt_iff_lt_mul hA).mpr (Nat.mod_lt n (Nat.mul_pos hp hA)))
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      ext n
      simp only [W, Finset.mem_filter]
      have hMod : (n % (p * A)) % A = n % A := Nat.mod_mod_of_dvd n (dvd_mul_left A p)
      constructor
      · rintro ⟨⟨hnS, hrem⟩, hdiv⟩
        refine ⟨hnS, ?_⟩
        have hQR := Nat.div_add_mod (n % (p * A)) A
        rw [hMod, hrem, hdiv, mul_comm A j] at hQR
        exact hQR.symm
      · rintro ⟨hnS, hx⟩
        have hr : n % A = a := by
          rw [← hMod, hx, Nat.add_comm (j * A) a, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
        refine ⟨⟨hnS, hr⟩, ?_⟩
        rw [hx, Nat.add_comm (j * A) a, Nat.add_mul_div_right a j hA,
          Nat.div_eq_zero_iff.mpr (Or.inr ha), zero_add]

end

end ExactFlickerTheorem.FlickerWaveform.VariableAnchor
