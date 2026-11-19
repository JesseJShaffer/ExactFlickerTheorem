module

public import FTDM_Orthogonal_WaveModulator.Experimental.PrimeEX_oscilloscope
public import FTDM_Orthogonal_WaveModulator.PseudoFTDMWaveform

set_option autoImplicit false

namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.Experimental.PseudoPrimeLike_Raster

@[expose] public section

/-- 2D mod-12 wave raster of Chain-2 PseudoSquares (`PS_SQ`) on residue `r < 12` across `t ∈ [t_0, t_0 + J)`. -/
def pseudoSquareMod12RasterSlice (r t_0 J : ℕ) : Finset ℕ :=
  ((Finset.Ico t_0 (t_0 + J)).image (fun t => 12 * t + r)).filter
    (fun n => ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_SQ)

private theorem pseudoSpecies_PS_SQ_imp_eq_sq {n : ℕ}
    (h_psq : ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_SQ) :
    ∃ S : ℕ, S ^ 2 = n := by
  rcases n with _ | _ | m
  · have h0 : ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf 0 = .PS_UNIT := rfl
    rw [h0] at h_psq; cases h_psq
  · have h1 : ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf 1 = .PS_UNIT := rfl
    rw [h1] at h_psq; cases h_psq
  · have hn_pos : 1 ≤ m + 2 := Nat.succ_le_succ (Nat.zero_le (m + 1))
    unfold ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf
      ExactSpecies.PseudoExactSpeciesDefinitions.presenceCoarse9Of at h_psq
    set I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of (m + 2)
    have hk_ell : I.k = 0 ∧ I.ell = 0 := by
      by_cases hk : I.k = 0 <;> by_cases hj : I.j = 0 <;> by_cases hl : I.ell = 0
      · simp [hk, hj, hl] at h_psq
      · simp [hk, hj, hl] at h_psq
      · exact ⟨hk, hl⟩
      · simp [hk, hj, hl] at h_psq
      · by_cases hk1 : I.k = 1 <;> simp [hk, hj, hl, hk1] at h_psq
      · simp [hk, hj, hl] at h_psq
      · simp [hk, hj, hl] at h_psq
      · simp [hk, hj, hl] at h_psq
    set D := ExactSpecies.PrimeEX.DehydratingPrimeEx.dehydrateNat (m + 2)
    have hR1 : ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateR D = 1 := by
      unfold ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateR
      have h0 : ∀ p ∈ D.support, D.linMap p = 0 := Finset.sum_eq_zero_iff.mp hk_ell.1
      exact Finset.prod_eq_one fun p hp => by rw [h0 p hp, pow_zero]
    have hC1 : ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateC D = 1 := by
      unfold ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateC
      have h0 : ∀ p ∈ D.support, D.cbMap p = 0 := Finset.sum_eq_zero_iff.mp hk_ell.2
      exact Finset.prod_eq_one fun p hp => by rw [h0 p hp, pow_zero]
    have hreh := ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateValue_dehydrateNat_eq hn_pos
    unfold ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateValue at hreh
    rw [hR1, hC1] at hreh
    exact ⟨ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateS D, by linarith⟩

theorem rough_chain2_pseudoSquare_confined_to_rail_one {n : ℕ}
    (h_cop : Nat.Coprime n 6)
    (h_psq : ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_SQ) :
    n % 12 = 1 ∧ n % 24 = 1 := by
  obtain ⟨S, hS_eq⟩ := pseudoSpecies_PS_SQ_imp_eq_sq h_psq
  rw [← hS_eq] at h_cop
  have hS_cop : Nat.Coprime S 6 :=
    (Nat.coprime_pow_left_iff (by norm_num : 0 < 2) S 6).mp h_cop
  have hnd2 : ¬ (2 ∣ S) := fun h2 =>
    (by norm_num : ¬ (2 ∣ 1)) (hS_cop.gcd_eq_one ▸ Nat.dvd_gcd h2 (by norm_num))
  have hnd3 : ¬ (3 ∣ S) := fun h3 =>
    (by norm_num : ¬ (3 ∣ 1)) (hS_cop.gcd_eq_one ▸ Nat.dvd_gcd h3 (by norm_num))
  set r := S % 24
  have hdm : 24 * (S / 24) + r = S := Nat.div_add_mod S 24
  have hr_lt : r < 24 := Nat.mod_lt S (by norm_num)
  have hr2 : r % 2 ≠ 0 := fun h0 =>
    hnd2 (hdm ▸ dvd_add ⟨12 * (S / 24), by ring⟩ (Nat.dvd_of_mod_eq_zero h0))
  have hr3 : r % 3 ≠ 0 := fun h0 =>
    hnd3 (hdm ▸ dvd_add ⟨8 * (S / 24), by ring⟩ (Nat.dvd_of_mod_eq_zero h0))
  have hmod24 : n % 24 = 1 := by
    rw [← hS_eq, ← hdm]
    have hsq_mod : (24 * (S / 24) + r) ^ 2 % 24 = r ^ 2 % 24 := by
      have hexp : (24 * (S / 24) + r) ^ 2 = r ^ 2 + (24 * (S / 24) ^ 2 + 2 * (S / 24) * r) * 24 := by ring
      rw [hexp, Nat.add_mul_mod_self_right]
    rw [hsq_mod]
    interval_cases r <;> first | rfl | exact False.elim (hr2 rfl) | exact False.elim (hr3 rfl)
  have hmod12 : n % 12 = 1 := by
    have hd : n % 12 = (n % 24) % 12 := (Nat.mod_mod_of_dvd n ⟨2, rfl⟩).symm
    rw [hd, hmod24]
  exact ⟨hmod12, hmod24⟩

private theorem slice_empty_of_rough_ne_one {r : ℕ} (t_0 J : ℕ)
    (hr_lt : r < 12) (hr_cop : Nat.Coprime r 6) (hr_ne1 : r ≠ 1) :
    pseudoSquareMod12RasterSlice r t_0 J = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  unfold pseudoSquareMod12RasterSlice at hn
  obtain ⟨himg, hpsq⟩ := Finset.mem_filter.mp hn
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp himg
  have hcop : Nat.Coprime (12 * t + r) 6 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := (12 * t + r).gcd 6
    have hg1 : g ∣ 12 * t + r := Nat.gcd_dvd_left _ _
    have hg6 : g ∣ 6 := Nat.gcd_dvd_right _ _
    have hg12t : g ∣ 12 * t := hg6.trans ⟨2 * t, by ring⟩
    have hgr : g ∣ r := (Nat.dvd_add_right hg12t).mp hg1
    exact Nat.dvd_one.mp (hr_cop.gcd_eq_one ▸ Nat.dvd_gcd hgr hg6)
  have hmod1 := (rough_chain2_pseudoSquare_confined_to_rail_one hcop hpsq).1
  rw [mul_comm 12 t, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt] at hmod1
  exact hr_ne1 hmod1

theorem pseudoSquareMod12Raster_empty_on_rails_5_7_11 (t_0 J : ℕ) :
    pseudoSquareMod12RasterSlice 5 t_0 J = ∅ ∧
    pseudoSquareMod12RasterSlice 7 t_0 J = ∅ ∧
    pseudoSquareMod12RasterSlice 11 t_0 J = ∅ :=
  ⟨slice_empty_of_rough_ne_one t_0 J (by norm_num) (by norm_num) (by norm_num),
   slice_empty_of_rough_ne_one t_0 J (by norm_num) (by norm_num) (by norm_num),
   slice_empty_of_rough_ne_one t_0 J (by norm_num) (by norm_num) (by norm_num)⟩

end

end ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.Experimental.PseudoPrimeLike_Raster
