module

public import LimitsAndBounds.PrimeGaps.MaxNextPrimeGap
public import LimitsAndBounds.LPFownershipRules

set_option autoImplicit false

namespace ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MaxNextPrimeGapInjectivity

@[expose] public section

theorem rough_odd_composite_lpf_injOn_short_cell
    {W_s q_up x_0 : ℕ} (S : Finset ℕ)
    (h_odd : ∀ x ∈ S, x % 2 = 1 ∧ CompositeKnowledgeRules.IsProperComposite x)
    (h_rough : ∀ x ∈ S, q_up ≤ LPFownershipRules.lpfOf x)
    (h_cell : ∀ x ∈ S, x_0 ≤ x ∧ x < x_0 + 2 * q_up) :
    Set.InjOn LPFownershipRules.lpfOf (↑S : Set ℕ) ∧
    S.card ≤ (S.image LPFownershipRules.lpfOf).card := by
  have _ := W_s
  have hlt_absurd : ∀ {x y : ℕ}, x ∈ S → y ∈ S → x < y → LPFownershipRules.lpfOf x ≠ LPFownershipRules.lpfOf y := by
    intro x y hx hy hlt heq
    set q := LPFownershipRules.lpfOf x
    obtain ⟨hx_odd, hxc⟩ := h_odd x hx
    obtain ⟨hy_odd, _⟩ := h_odd y hy
    obtain ⟨hq_pr, _, _⟩ := LPFownershipRules.composite_lpfOf_le_lpfCofactor hxc
    have hqx : q ∣ x := Nat.minFac_dvd x
    have hqy : q ∣ y := heq ▸ Nat.minFac_dvd y
    have hq_ne2 : q ≠ 2 := fun h2 => by
      have := Nat.mod_eq_zero_of_dvd (h2 ▸ hqx); linarith
    have hcop2 : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr fun hd =>
      hq_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq_pr).mp hd).symm
    have h2_diff : 2 ∣ (y - x) := by
      apply Nat.dvd_of_mod_eq_zero
      have hsub : (y - x) + x = y := Nat.sub_add_cancel hlt.le
      have hm := congrArg (· % 2) hsub
      rw [Nat.add_mod, hx_odd, hy_odd] at hm
      rcases Nat.mod_two_eq_zero_or_one (y - x) with h0 | h1
      · exact h0
      · rw [h1] at hm; norm_num at hm
    have h2q_dvd : 2 * q ∣ (y - x) := hcop2.mul_dvd_of_dvd_of_dvd h2_diff (Nat.dvd_sub hqy hqx)
    have h2q_le : 2 * q ≤ y - x := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) h2q_dvd
    have hq_ge : q_up ≤ q := h_rough x hx
    have hx_lo := (h_cell x hx).1
    have hy_hi := (h_cell y hy).2
    have := Nat.sub_add_cancel hlt.le; linarith
  have hinj : Set.InjOn LPFownershipRules.lpfOf (↑S : Set ℕ) := fun x hx y hy heq => by
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact absurd heq (hlt_absurd hx hy hlt)
    · rfl
    · exact absurd heq.symm (hlt_absurd hy hx hgt)
  exact ⟨hinj, (Finset.card_image_of_injOn hinj).symm.le⟩

/-- **Short-Cell Antitone Odd-Cofactor Spacing (`Z_2 + 2 ≤ Z_1`) & Square Floor (`q_max ^ 2 ≤ B`, `Bypassing` pp. 67–69, `R15`):** -/
theorem rough_cell_antitone_cofactor_spacing_and_upper_floor
    {q_up x_0 B x₁ x₂ q₁ q₂ : ℕ}
    (hx₁ : x₁ % 2 = 1 ∧ CompositeKnowledgeRules.IsProperComposite x₁)
    (hx₂ : x₂ % 2 = 1 ∧ CompositeKnowledgeRules.IsProperComposite x₂)
    (hq₁_lpf : q₁ = LPFownershipRules.lpfOf x₁)
    (hq₂_dvd : q₂ ∣ x₂) (hq₂_odd : q₂ % 2 = 1)
    (h_rough : q_up ≤ q₁) (hq_lt : q₁ < q₂)
    (h_cell₁ : x_0 ≤ x₁ ∧ x₁ < x_0 + 2 * q_up)
    (h_cell₂ : x_0 ≤ x₂ ∧ x₂ < x_0 + 2 * q_up)
    (hx₂_le_B : x₂ ≤ B) (hq₂_lpf : q₂ = LPFownershipRules.lpfOf x₂) :
    let Z₁ := x₁ / q₁
    let Z₂ := x₂ / q₂
    Z₂ + 2 ≤ Z₁ ∧ q₂ * q₂ ≤ B := by
  dsimp only
  set Z₁ := x₁ / q₁
  set Z₂ := x₂ / q₂
  obtain ⟨hq1_pr, hq1_le_Z1, _⟩ := LPFownershipRules.composite_lpfOf_le_lpfCofactor hx₁.2
  obtain ⟨_, hq2_le_Z2, _⟩ := LPFownershipRules.composite_lpfOf_le_lpfCofactor hx₂.2
  rw [← hq₁_lpf] at hq1_pr hq1_le_Z1
  have hZ1_eq : LPFownershipRules.lpfCofactor x₁ = Z₁ := by
    dsimp only [Z₁, LPFownershipRules.lpfCofactor]; rw [hq₁_lpf]; rfl
  have hZ2_eq : LPFownershipRules.lpfCofactor x₂ = Z₂ := by
    dsimp only [Z₂, LPFownershipRules.lpfCofactor]; rw [hq₂_lpf]; rfl
  rw [hZ1_eq] at hq1_le_Z1
  rw [hZ2_eq] at hq2_le_Z2
  have hmul1 : q₁ * Z₁ = x₁ := Nat.mul_div_cancel' (hq₁_lpf ▸ Nat.minFac_dvd x₁)
  have hmul2 : q₂ * Z₂ = x₂ := Nat.mul_div_cancel' hq₂_dvd
  have hsq_B : q₂ * q₂ ≤ B := by
    have hq2_Z2 : q₂ ≤ Z₂ := by rw [hq₂_lpf]; exact hq2_le_Z2
    exact ((Nat.mul_le_mul_left q₂ hq2_Z2).trans hmul2.le).trans hx₂_le_B
  have hq1_odd : q₁ % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one q₁ with h0 | h1
    · rw [← hmul1, Nat.mul_mod, h0] at hx₁; norm_num at hx₁
    · exact h1
  have hZ1_odd : Z₁ % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one Z₁ with h0 | h1
    · rw [← hmul1, Nat.mul_mod, h0] at hx₁; norm_num at hx₁
    · exact h1
  have hZ2_odd : Z₂ % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one Z₂ with h0 | h1
    · rw [← hmul2, Nat.mul_mod, h0] at hx₂; norm_num at hx₂
    · exact h1
  have hq_step : q₁ + 2 ≤ q₂ := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hq_lt) with heq | hgt
    · exfalso; rw [← heq] at hq₂_odd; change (q₁ + 1) % 2 = 1 at hq₂_odd; rw [Nat.add_mod, hq1_odd] at hq₂_odd; norm_num at hq₂_odd
    · exact Nat.succ_le_of_lt hgt
  have hZ_lt : Z₂ < Z₁ := by
    by_contra hge
    have hZ1_le_Z2 : Z₁ ≤ Z₂ := Nat.le_of_not_lt hge
    have hx_jump : x₁ + 2 * q_up ≤ x₂ := by
      calc x₁ + 2 * q_up ≤ q₁ * Z₁ + 2 * Z₁ := by linarith [h_rough.trans hq1_le_Z1]
        _ = (q₁ + 2) * Z₁ := by ring
        _ ≤ q₂ * Z₁ := Nat.mul_le_mul_right Z₁ hq_step
        _ ≤ q₂ * Z₂ := Nat.mul_le_mul_left q₂ hZ1_le_Z2
        _ = x₂ := hmul2
    linarith [h_cell₁.1, h_cell₂.2]
  refine ⟨?_, hsq_B⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hZ_lt) with heq | hgt
  · exfalso; rw [← heq] at hZ1_odd; change (Z₂ + 1) % 2 = 1 at hZ1_odd; rw [Nat.add_mod, hZ2_odd] at hZ1_odd; norm_num at hZ1_odd
  · exact Nat.succ_le_of_lt hgt

end

end ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MaxNextPrimeGapInjectivity
