module

public import LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore

/-- A translated promoted wave is dead exactly when every physical old
subwave is dead. The same phase is retained on all copies. -/
theorem full_subwave_dead_iff {A q δ j : ℕ} (hA : 0 < A) :
    waveIsDead (q * A) δ j ↔
      ∀ k : ℕ, k < q → waveIsDead A δ (q * j + k) := by
  constructor
  · intro hmacro k hk x hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hx
    apply hmacro x
    apply Finset.mem_Ico.mpr
    have hleft : j * (q * A) + δ = (q * j) * A + δ := by ring
    have hright : (j + 1) * (q * A) + δ = (q * j + q) * A + δ := by ring
    have hkle : q * j + k + 1 ≤ q * j + q := by nlinarith
    have hmul := Nat.mul_le_mul_right A hkle
    constructor
    · nlinarith [hleft]
    · nlinarith [hright, hmul]
  · intro hsub x hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hx
    let d := x - (j * (q * A) + δ)
    let k := d / A
    have hd_eq : j * (q * A) + δ + d = x := Nat.add_sub_of_le hlo
    have hd_lt : d < q * A := by nlinarith
    have hk : k < q := (Nat.div_lt_iff_lt_mul hA).mpr hd_lt
    have hd_mod : k * A + d % A = d := by
      dsimp only [k]
      rw [mul_comm]
      exact Nat.div_add_mod d A
    have hrem : d % A < A := Nat.mod_lt d hA
    have hstart : (q * j + k) * A + δ = j * (q * A) + δ + k * A := by ring
    have hfinish : (q * j + k + 1) * A + δ =
        j * (q * A) + δ + k * A + A := by ring
    apply hsub k hk x
    apply Finset.mem_Ico.mpr
    constructor
    · rw [hstart]
      nlinarith [hd_eq, hd_mod, Nat.zero_le (d % A)]
    · rw [hfinish]
      nlinarith [hd_eq, hd_mod, hrem]

/-- A bound on the first `q`-fold old-wave expiration promotes one new
wave without requiring the old adjacent-pair bound at that address. -/
theorem q_run_prefix_promotes_live {A q δ J j : ℕ}
    (hA : 0 < A) (hq : 0 < q) (hj : 1 ≤ j)
    (hidx : q * j + q ≤ J)
    (hprefix : ∀ i : ℕ, 1 ≤ i → i + q ≤ J →
      ¬ (∀ k : ℕ, k < q → waveIsDead A δ (i + k))) :
    ¬ waveIsDead (q * A) δ j := by
  intro hdead
  have hi : 1 ≤ q * j := by nlinarith
  exact hprefix (q * j) hi hidx ((full_subwave_dead_iff hA).mp hdead)

/-- The first aligned single wave fits after the lower square once its
width is at most the shell index. -/
theorem single_wave_after_square {N B δ : ℕ}
    (hB : 0 < B) (hδ : δ < B) (hBN : B ≤ N) :
    ∃ j : ℕ, 1 ≤ j ∧ N * N < j * B + δ ∧
      j * B + δ ≤ N * N + B ∧
      (j + 1) * B + δ ≤ (N + 1) * (N + 1) := by
  let m := N * N + 1 - δ
  let j := (m + B - 1) / B
  have hδle : δ ≤ N * N := by nlinarith
  have hm_eq : m + δ = N * N + 1 := Nat.sub_add_cancel (by nlinarith : δ ≤ N * N + 1)
  have hm_pos : 1 ≤ m := by nlinarith
  have hmb : 1 ≤ m + B := by nlinarith
  have hmb_eq : m + B - 1 + 1 = m + B := Nat.sub_add_cancel hmb
  have hmod : (m + B - 1) % B < B := Nat.mod_lt _ hB
  have hdiv : j * B + (m + B - 1) % B = m + B - 1 := by
    dsimp only [j]
    rw [mul_comm]
    exact Nat.div_add_mod (m + B - 1) B
  have hjpos : 1 ≤ j := (Nat.le_div_iff_mul_le hB).mpr (by nlinarith)
  have hstart_lo : N * N < j * B + δ := by nlinarith
  have hstart_hi : j * B + δ ≤ N * N + B := by
    nlinarith [Nat.zero_le ((m + B - 1) % B)]
  refine ⟨j, hjpos, hstart_lo, hstart_hi, ?_⟩
  nlinarith [hstart_hi, hBN]

/-- Hybrid relay: the old `q`-run source certificate supplies one full
new-width wave on a shell. It needs the old physical prefix through the
new wave's upper endpoint. -/
theorem q_run_single_wave_shell_receiver {N A q δ J : ℕ}
    (hA : 0 < A) (hq : 0 < q) (hδ : δ < A)
    (hBN : q * A ≤ N)
    (hhorizon : N * N + 2 * (q * A) ≤ J * A + δ)
    (hprefix : ∀ i : ℕ, 1 ≤ i → i + q ≤ J →
      ¬ (∀ k : ℕ, k < q → waveIsDead A δ (i + k))) :
    ∃ p : ℕ, Nat.Prime p ∧ N * N < p ∧ p < (N + 1) * (N + 1) := by
  have hB : 0 < q * A := Nat.mul_pos hq hA
  have hδB : δ < q * A := by
    have hqA : A ≤ q * A := by nlinarith
    exact hδ.trans_le hqA
  obtain ⟨j, hj, hlo, hstart, hhi⟩ := single_wave_after_square hB hδB hBN
  have hend : (j + 1) * (q * A) + δ ≤ N * N + 2 * (q * A) := by
    nlinarith [hstart]
  have hidxEq : (q * j + q) * A + δ = (j + 1) * (q * A) + δ := by ring
  have hidx : q * j + q ≤ J := by
    by_contra hnot
    have hlt : J < q * j + q := Nat.lt_of_not_ge hnot
    have hmul := Nat.mul_lt_mul_of_pos_right hlt hA
    nlinarith [hidxEq, hend, hhorizon, hmul]
  exact live_frame_to_legendre hlo hhi
    (q_run_prefix_promotes_live hA hq hj hidx hprefix)

/-- A `q`-fold expiration prefix hands a promoted single-wave certificate
through a later takeover shell. The strict arithmetic producer remains an
explicit premise. -/
theorem q_run_single_wave_stage_handoff {A q δ J H : ℕ}
    (hA : 0 < A) (hq : 0 < q) (hδ : δ < A)
    (hthreshold : (H - 1) * (H - 1) + 2 * (q * A) ≤ J * A + δ)
    (hprefix : ∀ i : ℕ, 1 ≤ i → i + q ≤ J →
      ¬ (∀ k : ℕ, k < q → waveIsDead A δ (i + k))) :
    ∀ N : ℕ, q * A ≤ N → N < H →
      ∃ p : ℕ, Nat.Prime p ∧ N * N < p ∧ p < (N + 1) * (N + 1) := by
  intro N hBN hNH
  have hNle : N ≤ H - 1 := Nat.le_sub_one_of_lt hNH
  have hsq : N * N ≤ (H - 1) * (H - 1) := Nat.mul_le_mul hNle hNle
  exact q_run_single_wave_shell_receiver hA hq hδ hBN
    (by nlinarith [hsq, hthreshold]) hprefix

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
