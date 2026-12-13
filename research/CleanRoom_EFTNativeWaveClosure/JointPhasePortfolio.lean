module

public import PhasePortfolioGap
public import NativeShadowCollisionCapacity

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion

theorem adjacent_pair_dead_iff_strip {W δ j : ℕ} :
    (waveIsDead W δ j ∧ waveIsDead W δ (j + 1)) ↔
      ∀ x ∈ Finset.Ico (j * W + δ) ((j + 2) * W + δ), ¬ x.Prime := by
  have h₁ : j * W + δ ≤ (j + 1) * W + δ := by nlinarith
  have h₂ : (j + 1) * W + δ ≤ (j + 2) * W + δ := by nlinarith
  constructor
  · rintro ⟨ha, hb⟩ x hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hx
    rcases lt_or_ge x ((j + 1) * W + δ) with h | h
    · exact ha x (Finset.mem_Ico.mpr ⟨hlo, h⟩)
    · exact hb x (Finset.mem_Ico.mpr ⟨h, hhi⟩)
  · intro h
    constructor
    · intro x hx
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hx
      exact h x (Finset.mem_Ico.mpr ⟨hlo, hhi.trans_le h₂⟩)
    · intro x hx
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hx
      exact h x (Finset.mem_Ico.mpr ⟨h₁.trans hlo, hhi⟩)

/-- Simultaneous failure of the two phases at the same wave index
is precisely failure on their extended physical strip. -/
theorem joint_pairs_dead_iff_extended_strip {W j : ℕ} (hW : 1 ≤ W) :
    ((waveIsDead W 0 j ∧ waveIsDead W 0 (j + 1)) ∧
      (waveIsDead W 2 j ∧ waveIsDead W 2 (j + 1))) ↔
    ∀ x ∈ Finset.Ico (j * W) ((j + 2) * W + 2), ¬ x.Prime := by
  rw [adjacent_pair_dead_iff_strip, adjacent_pair_dead_iff_strip]
  simp only [Nat.add_zero]
  have hjoin : j * W + 2 ≤ (j + 2) * W := by nlinarith
  constructor
  · rintro ⟨hzero, htwo⟩ x hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hx
    rcases lt_or_ge x ((j + 2) * W) with h | h
    · exact hzero x (Finset.mem_Ico.mpr ⟨hlo, h⟩)
    · exact htwo x (Finset.mem_Ico.mpr ⟨hjoin.trans h, hhi⟩)
  · intro h
    constructor
    · intro x hx
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hx
      exact h x (Finset.mem_Ico.mpr ⟨hlo, by linarith⟩)
    · intro x hx
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hx
      exact h x (Finset.mem_Ico.mpr ⟨by linarith, hhi⟩)

/-- At an even width only the final odd exit address can rescue an
already dead phase-zero pair at the same index. -/
theorem joint_pairs_dead_iff_exit {W j : ℕ} (hW : 2 ≤ W) (hEven : 2 ∣ W) :
    ((waveIsDead W 0 j ∧ waveIsDead W 0 (j + 1)) ∧
      (waveIsDead W 2 j ∧ waveIsDead W 2 (j + 1))) ↔
    ((waveIsDead W 0 j ∧ waveIsDead W 0 (j + 1)) ∧ ¬ ((j + 2) * W + 1).Prime) := by
  rw [joint_pairs_dead_iff_extended_strip (by linarith : 1 ≤ W), adjacent_pair_dead_iff_strip]
  simp only [Nat.add_zero]
  let b := (j + 2) * W
  have hbase : j * W ≤ b := by dsimp [b]; nlinarith
  have hlarge : 2 < b := by dsimp [b]; nlinarith
  have hb : ¬ b.Prime := by
    intro hp
    have hbdiv : 2 ∣ b := dvd_mul_of_dvd_right hEven (j + 2)
    rcases hp.eq_one_or_self_of_dvd 2 hbdiv with h | h
    · norm_num at h
    · exact (ne_of_lt hlarge) h
  constructor
  · intro h
    exact ⟨fun x hx => h x (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hx).1, by
      have := (Finset.mem_Ico.mp hx).2; linarith⟩),
      h (b + 1) (Finset.mem_Ico.mpr ⟨by linarith, by change b + 1 < b + 2; linarith⟩)⟩
  · rintro ⟨hstrip, hexit⟩ x hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hx
    change x < b + 2 at hhi
    rcases lt_trichotomy x b with h | h | h
    · exact hstrip x (Finset.mem_Ico.mpr ⟨hlo, h⟩)
    · exact h ▸ hb
    · have he : x = b + 1 := by linarith
      exact he ▸ hexit

/-- The exit slot extends lane one to three consecutive copies. If
both phases expire, all three copies require different square-onset
owners from the generated bank. -/
theorem joint_expiration_third_owner_onset (n j : ℕ) (hj : 1 ≤ j)
    (hdead : let W := (generatedStage n).primorial
      (waveIsDead W 0 j ∧ waveIsDead W 0 (j + 1)) ∧
      (waveIsDead W 2 j ∧ waveIsDead W 2 (j + 1))) :
    genPrimeAt (n + 3) ^ 2 ≤ (j + 2) * (generatedStage n).primorial + 1 := by
  let W := (generatedStage n).primorial
  let x (i : ℕ) := W * (j + i) + 1
  let owner (i : ℕ) := (x i).minFac
  let B := (Finset.range 3).image owner
  have hWeq : W = genPrimorial n := (generatedStage_invariant n).2.2.1
  have hW : 2 ≤ W := hWeq ▸ genPrimorial_two_le n
  have hLane : 1 ∈ (generatedStage n).rawUnitCoset := by
    rw [(generatedStage_invariant n).2.2.2.1]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [← hWeq]; linarith), Nat.coprime_one_left _⟩
  have hq : 2 < genPrimeAt (n + 1) := (genPrimeAt_prime n).two_le.trans_lt (genPrimeAt_step_lt n)
  have hcard : B.card = 3 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    apply (native_stage_lane_owner_injective n j 1 hj hLane).mono
    intro i hi
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr
      ((Finset.mem_range.mp (Finset.mem_coe.mp hi)).trans_le (Nat.succ_le_of_lt hq)))
  have hstrip := (joint_pairs_dead_iff_extended_strip (by linarith : 1 ≤ W)).mp hdead
  by_contra! hb
  have hsub : B ⊆ {genPrimeAt (n + 1), genPrimeAt (n + 2)} := by
    intro p hpB
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hpB
    have hi2 : i ≤ 2 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hxi : 2 ≤ x i := hW.trans ((Nat.le_mul_of_pos_right W (by linarith : 0 < j + i)).trans
      (Nat.le_add_right _ _))
    have hp : (owner i).Prime := Nat.minFac_prime (by
      intro h; rw [h] at hxi; norm_num at hxi)
    have hxp : x i ≤ (j + 2) * W + 1 := by
      dsimp [x]; nlinarith [Nat.mul_le_mul_left W (Nat.add_le_add_left hi2 j)]
    have hnp := hstrip (x i) (Finset.mem_Ico.mpr ⟨by dsimp [x]; nlinarith, by linarith⟩)
    have hsq : (owner i) ^ 2 ≤ x i := Nat.minFac_sq_le_self (by linarith) hnp
    have hlo : genPrimeAt (n + 1) ≤ owner i :=
      native_stage_unit_composite_owner_ge_next n (j + i) 1 hLane hxi
    have hhi : owner i < genPrimeAt (n + 3) := by
      by_contra! hg
      exact not_le_of_gt hb
        ((Nat.pow_le_pow_left hg 2).trans (hsq.trans hxp))
    rcases eq_or_lt_of_le hlo with h₁ | h₁
    · exact Finset.mem_insert.mpr (Or.inl h₁.symm)
    · rcases lt_trichotomy (owner i) (genPrimeAt (n + 2)) with h₂ | h₂ | h₂
      · exact ((genPrimeAt_and_genPrimorial_spec (n + 1)).2.2.2.2.2 _ h₁ h₂ hp).elim
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h₂))
      · exact ((genPrimeAt_and_genPrimorial_spec (n + 2)).2.2.2.2.2 _ h₂ hhi hp).elim
  have hc := Finset.card_le_card hsub
  rw [hcard] at hc
  have htwo : ({genPrimeAt (n + 1), genPrimeAt (n + 2)} : Finset ℕ).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  linarith

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
