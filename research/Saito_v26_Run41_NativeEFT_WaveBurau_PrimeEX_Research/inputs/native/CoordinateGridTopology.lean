module

public import Topologies.ModularTopologies
public import Topologies.GeometricTopologies

set_option autoImplicit false

namespace ExactFlickerTheorem.Topologies.CoordinateGridTopology

@[expose] public section

/-- Canonical 2D anchor-grid coordinate `(t_wave, r_slot)` (`t_wave = 0` = Prefix `[1, A)`, `t_wave ≥ 1` = Wave `t` `[tA, (t+1)A)`). -/
structure GridCoord (A : ℕ) where
  t_wave : ℕ
  r_slot : ℕ
  h_slot_lt : r_slot < A
  deriving DecidableEq, Repr

def toGridCoord (A : ℕ) (hA : 1 ≤ A) (n : ℕ) : GridCoord A :=
  ⟨n / A, n % A, Nat.mod_lt n hA⟩

def ofGridCoord {A : ℕ} (c : GridCoord A) : ℕ := A * c.t_wave + c.r_slot

def prefixGridFinset (A : ℕ) : Finset ℕ := Finset.Ico 1 A
def waveGridFinset (A t : ℕ) : Finset ℕ := Finset.Ico (t * A) ((t + 1) * A)

/-- Diagonal shear coordinate `diagX A p m = A + (m - p)` across vertical modulus fibers `m ≥ p` (`ModularLighthouseAndPhaseCapacityBridge`). -/
def diagX (A p m : ℕ) : ℕ := A + (m - p)

/-- **`2026-10-12` §7 Segment Coordinate Transport `(j, t) ↦ (j + h, t - h * γ)`:**
    Moves `h` full `A = γ * W` wave segments between the wave index `j` and the local `W`-coset index `t` (`h * γ ≤ t`). -/
def transportWaveCosetPair (γ j t h : ℕ) : ℕ × ℕ :=
  (j + h, t - h * γ)

/-- 6D Squarorial residual floor lift `α(r) = (r / q_0, ..., r / q_5)`. -/
def alpha6DLift (q : Fin 6 → ℕ) (r : ℕ) : Fin 6 → ℕ := fun i => r / q i

theorem ofGridCoord_toGridCoord {A : ℕ} (hA : 1 ≤ A) (n : ℕ) :
    ofGridCoord (toGridCoord A hA n) = n :=
  Nat.div_add_mod n A

theorem natPos_partition_prefix_and_waves {A n : ℕ} (hA : 2 ≤ A) (hn : 1 ≤ n) :
    (n ∈ prefixGridFinset A ∧ n / A = 0) ∨ (1 ≤ n / A ∧ n ∈ waveGridFinset A (n / A)) := by
  unfold prefixGridFinset waveGridFinset
  rcases lt_or_ge n A with hlt | hge
  · left
    exact ⟨Finset.mem_Ico.mpr ⟨hn, hlt⟩, Nat.div_eq_zero_iff.mpr (Or.inr hlt)⟩
  · right
    have hA_pos : 0 < A := by linarith
    have hdiv_pos : 1 ≤ n / A := Nat.div_pos hge hA_pos
    have hdm : A * (n / A) + n % A = n := Nat.div_add_mod n A
    have hrem_le : n % A + 1 ≤ A := Nat.succ_le_of_lt (Nat.mod_lt n hA_pos)
    refine ⟨hdiv_pos, Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩
    · rw [mul_comm]
      exact Nat.le.intro hdm
    · have hexp : (n / A + 1) * A = A * (n / A) + A := by ring
      exact Nat.lt_of_succ_le (by linarith)

theorem diag_shear_invariant {A p m : ℕ} (hpm : p ≤ m) (hpA : p ≤ A) :
    diagX A p m - m = A - p := by
  unfold diagX
  have h1 : A + (m - p) = (A - p) + m := by
    have ha : A - p + p = A := Nat.sub_add_cancel hpA
    have hm : m - p + p = m := Nat.sub_add_cancel hpm
    linarith
  rw [h1, Nat.add_sub_cancel_right]

theorem lighthouse_reflected_linear_residual {A p m : ℕ}
    (hdvd : m ∣ A) (hp0 : 0 < p) (hpm : p < m) (hmA : m ≤ A) :
    (A - p) % m = m - p := by
  rcases hdvd with ⟨k, hk⟩
  rcases k with _ | k'
  · rw [mul_zero] at hk
    linarith
  · have hrew : A - p = (m - p) + k' * m := by
      apply Nat.sub_eq_of_eq_add
      have hmul : m * (k' + 1) = m + k' * m := by ring
      have hmp : m - p + p = m := Nat.sub_add_cancel (Nat.le_of_lt hpm)
      linarith
    have hlt : m - p < m := Nat.sub_lt (lt_trans hp0 hpm) hp0
    rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

theorem lighthouse_reverse_residual_and_reflected_primality {A p m : ℕ}
    (hp2 : 2 ≤ p) (hpA : p ≤ A) :
    (m ∣ A → p < m → m ≤ A → m - ((A - p) % m) = p) ∧
    ((∀ d ∈ Finset.Ico 2 p, d ∣ A) →
      (Nat.Prime p ↔ ∀ d ∈ Finset.Ico 2 p, (A - p) % d ≠ 0)) := by
  refine ⟨?_, ?_⟩
  · intro hdvd hpm hmA
    rw [lighthouse_reflected_linear_residual hdvd (by linarith) hpm hmA]
    exact Nat.sub_sub_self (Nat.le_of_lt hpm)
  · intro hall_dvd
    have hdvd_refl_iff : ∀ d ∈ Finset.Ico 2 p, (A - p) % d = 0 ↔ d ∣ p := by
      intro d hd_mem
      obtain ⟨k, hk⟩ := hall_dvd d hd_mem
      have hd_pos : 0 < d := by
        have := (Finset.mem_Ico.mp hd_mem).1
        linarith
      rw [← Nat.dvd_iff_mod_eq_zero]
      constructor
      · rintro ⟨u, hu⟩
        have hAp : A - p + p = A := Nat.sub_add_cancel hpA
        have hdu_le : d * u ≤ d * k := by linarith
        have hu_le_k : u ≤ k := le_of_mul_le_mul_left hdu_le hd_pos
        have hsub : d * (k - u) + d * u = d * k := by
          rw [← mul_add, Nat.sub_add_cancel hu_le_k]
        exact ⟨k - u, by linarith⟩
      · rintro ⟨q, hq⟩
        have hq_le_k : q ≤ k :=
          le_of_mul_le_mul_left (by linarith : d * q ≤ d * k) hd_pos
        have hsub : d * (k - q) + d * q = d * k := by
          rw [← mul_add, Nat.sub_add_cancel hq_le_k]
        refine ⟨k - q, ?_⟩
        exact Nat.sub_eq_of_eq_add (by linarith)
    constructor
    · intro hp d hd_mem hmod0
      obtain ⟨hd2, hdp⟩ := Finset.mem_Ico.mp hd_mem
      have hdp_dvd : d ∣ p := (hdvd_refl_iff d hd_mem).mp hmod0
      rcases hp.eq_one_or_self_of_dvd d hdp_dvd with rfl | rfl <;> linarith
    · intro hno_zero
      by_contra hnp
      have hm_prime : Nat.Prime p.minFac := Nat.minFac_prime (by linarith)
      have hm_lt : p.minFac < p := by
        by_contra hge
        have hpeq : p.minFac = p :=
          le_antisymm (Nat.minFac_le (by linarith)) (Nat.le_of_not_gt hge)
        exact hnp (hpeq ▸ hm_prime)
      have hm_mem : p.minFac ∈ Finset.Ico 2 p := Finset.mem_Ico.mpr ⟨hm_prime.two_le, hm_lt⟩
      exact hno_zero p.minFac hm_mem ((hdvd_refl_iff p.minFac hm_mem).mpr (Nat.minFac_dvd p))

theorem diagonal_quotient_band_shear_step {X m Q : ℕ}
    (_hm : 0 < m) (hQ1 : 1 ≤ Q) (h_lo : X / m = Q) (h_hi : (X + 1) / (m + 1) = Q) :
    (X + 1) % (m + 1) + (Q - 1) = X % m := by
  have h1 : m * (X / m) + X % m = X := Nat.div_add_mod X m
  have h2 : (m + 1) * ((X + 1) / (m + 1)) + (X + 1) % (m + 1) = X + 1 :=
    Nat.div_add_mod (X + 1) (m + 1)
  rw [h_lo] at h1
  rw [h_hi] at h2
  have hexp : (m + 1) * Q = m * Q + Q := by ring
  rw [hexp] at h2
  have hQsub : Q - 1 + 1 = Q := Nat.sub_add_cancel hQ1
  linarith

theorem segment_coord_transport_and_ray_qr_progression {W γ j t h u k q : ℕ}
    (h_le : h * γ ≤ t) (hq : 0 < q) :
    let (j', t') := transportWaveCosetPair γ j t h
    j' * (γ * W) + t' * W + u = j * (γ * W) + t * W + u ∧
    ((t + k * q) * W + u) % q = (t * W + u) % q ∧
    ((t + k * q) * W + u) / q = (t * W + u) / q + k * W := by
  dsimp only [transportWaveCosetPair]
  have ht_eq : t = (t - h * γ) + h * γ := (Nat.sub_add_cancel h_le).symm
  have h1 : (j + h) * (γ * W) + (t - h * γ) * W + u = j * (γ * W) + t * W + u := by
    conv_rhs => rw [ht_eq]
    ring
  have hray : (t + k * q) * W + u = (t * W + u) + (k * W) * q := by ring
  refine ⟨h1, ?_, ?_⟩
  · rw [hray, Nat.add_mul_mod_self_right]
  · rw [hray, Nat.add_mul_div_right _ _ hq]

end

end ExactFlickerTheorem.Topologies.CoordinateGridTopology
