module

public import FTDM_Orthogonal_WaveModulator.Experimental.PrimeEX_oscilloscope
public import ExactSpecies.FourRailPrimeSpecies

set_option autoImplicit false

namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.Experimental.PrimeLike_Raster

@[expose] public section

/-- 2D mod-12 wave raster cell `(t_wave, rail)` extracting primes `12 * t_wave + r` for `t_wave ∈ [t_0, t_0 + J)`. -/
def primeMod12RasterSlice
    (rail : ExactSpecies.FourRailPrimeSpecies.Mod12PrimeRail) (t_0 J : ℕ) : Finset ℕ :=
  let r := ExactSpecies.FourRailPrimeSpecies.mod12RailResidue rail
  ((Finset.Ico t_0 (t_0 + J)).image (fun t => 12 * t + r)).filter
    (fun n => 2 ≤ n && Topologies.Domains.PvenDomains.detectionZeroSupport n == ∅)

private theorem mem_primeMod12RasterSlice_iff
    (rail : ExactSpecies.FourRailPrimeSpecies.Mod12PrimeRail) (t_0 J n : ℕ) :
    n ∈ primeMod12RasterSlice rail t_0 J ↔
      n ∈ Finset.Ico (12 * t_0) (12 * (t_0 + J)) ∧
      Nat.Prime n ∧
      n % 12 = ExactSpecies.FourRailPrimeSpecies.mod12RailResidue rail := by
  set r := ExactSpecies.FourRailPrimeSpecies.mod12RailResidue rail
  have hr_bounds : 1 ≤ r ∧ r < 12 := by
    cases rail <;> simp [r, ExactSpecies.FourRailPrimeSpecies.mod12RailResidue]
  have hbool : ∀ m : ℕ,
      ((2 ≤ m && Topologies.Domains.PvenDomains.detectionZeroSupport m == ∅) = true) ↔
        2 ≤ m ∧ Topologies.Domains.PvenDomains.detectionZeroSupport m = ∅ := by
    intro m; by_cases hm : 2 ≤ m <;> simp [hm]
  unfold primeMod12RasterSlice
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Ico, hbool]
  constructor
  · rintro ⟨⟨t, ⟨ht_lo, ht_hi⟩, rfl⟩, hn2, hd0⟩
    have hp : Nat.Prime (12 * t + r) :=
      (Topologies.Domains.PvenDomains.c04_prime_iff_unit_terminal hn2).1.mpr hd0
    have hlo : 12 * t_0 ≤ 12 * t + r := by linarith
    have hhi : 12 * t + r < 12 * (t_0 + J) := by
      have ht1 : t + 1 ≤ t_0 + J := Nat.succ_le_of_lt ht_hi
      linarith [Nat.mul_le_mul_left 12 ht1]
    have hmod : (12 * t + r) % 12 = r := by
      rw [mul_comm 12 t, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_bounds.2]
    exact ⟨⟨hlo, hhi⟩, hp, hmod⟩
  · rintro ⟨⟨hn_lo, hn_hi⟩, hp, hmod⟩
    have hd0 : Topologies.Domains.PvenDomains.detectionZeroSupport n = ∅ :=
      (Topologies.Domains.PvenDomains.c04_prime_iff_unit_terminal hp.two_le).1.mp hp
    refine ⟨⟨n / 12, ⟨?_, ?_⟩, ?_⟩, hp.two_le, hd0⟩
    · exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 12)).mpr (by linarith)
    · exact (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 12)).mpr (by linarith)
    · change 12 * (n / 12) + r = n
      rw [← hmod]; exact Nat.div_add_mod n 12

theorem primeMod12Raster_four_rail_union_eq_primes_in_waves {t_0 J : ℕ} (ht : 1 ≤ t_0) :
    primeMod12RasterSlice .R1 t_0 J ∪ primeMod12RasterSlice .R5 t_0 J ∪
    primeMod12RasterSlice .R7 t_0 J ∪ primeMod12RasterSlice .R11 t_0 J =
      (Finset.Ico (12 * t_0) (12 * (t_0 + J))).filter Nat.Prime := by
  ext n
  simp only [Finset.mem_union, Finset.mem_filter, mem_primeMod12RasterSlice_iff,
    ExactSpecies.FourRailPrimeSpecies.mod12RailResidue]
  constructor
  · rintro (((⟨hI, hp, _⟩ | ⟨hI, hp, _⟩) | ⟨hI, hp, _⟩) | ⟨hI, hp, _⟩) <;> exact ⟨hI, hp⟩
  · rintro ⟨hI, hp⟩
    have hn12 : 12 ≤ n := le_trans (by linarith : 12 ≤ 12 * t_0) (Finset.mem_Ico.mp hI).1
    have hcop6 : Nat.Coprime n 6 := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne1
      set g := n.gcd 6
      have hg_dvd_n : g ∣ n := Nat.gcd_dvd_left n 6
      have hg_dvd_6 : g ∣ 6 := Nat.gcd_dvd_right n 6
      rcases hp.eq_one_or_self_of_dvd g hg_dvd_n with hg1 | hgn
      · exact hne1 hg1
      · linarith [Nat.le_of_dvd (by norm_num : 0 < 6) (hgn ▸ hg_dvd_6)]
    have hmem := ExactSpecies.FourRailPrimeSpecies.rough_purePk_mod12_rail_determined_by_factors hcop6
    unfold Topologies.PrimeModularSignatures.mod12UnitRailsFinset at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h5 | h7 | h11
    · exact Or.inl (Or.inl (Or.inl ⟨hI, hp, h1⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hI, hp, h5⟩))
    · exact Or.inl (Or.inr ⟨hI, hp, h7⟩)
    · exact Or.inr ⟨hI, hp, h11⟩

end

end ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.Experimental.PrimeLike_Raster
