import Goldbach.Research.LegendreWaveSurvival.VerticalCrest
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import Goldbach.limits.PureNDyadicPrimeSupply
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset PrimePulseGenerator.FactorialPrimorialGeneratorSource
open Goldbach.limits.PureNDyadicPrimeSupply
open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

/-- One height per small source. This bounds even the whole prefix,
independently of how many rungs change inside the wave. -/
def towerCap (Y : ℕ) :=
  ∏ p ∈ derivedGeneratorFinset Y.sqrt, p^(Nat.log p Y)

theorem tower_pos (Y : ℕ) : 0 < towerCap Y :=
  prod_pos fun _ h => pow_pos (mem_derivedGeneratorFinset_iff_prime.mp h).2.pos _

theorem tower_limit {Y : ℕ} (hy : 0 < Y) : towerCap Y ≤ Y^Y.sqrt := by
  have hs : derivedGeneratorFinset Y.sqrt ⊆ Icc 1 Y.sqrt := by
    intro p hp
    have h := mem_derivedGeneratorFinset_iff_prime.mp hp
    exact mem_Icc.mpr ⟨h.2.pos,h.1⟩
  have hcard : (derivedGeneratorFinset Y.sqrt).card ≤ Y.sqrt := by
    simpa using card_le_card hs
  calc
    _ ≤ ∏ _p ∈ derivedGeneratorFinset Y.sqrt, Y :=
      prod_le_prod fun _ _ => Nat.pow_log_le_self _ hy.ne'
    _ ≤ _ := by rw [prod_const]; exact Nat.pow_le_pow_right hy hcard

theorem height_in_tower {p Y : ℕ} (hp : Nat.Prime p) (hl : p ≤ Y.sqrt) :
    Nat.log p Y ≤ (towerCap Y).factorization p := by
  have hmem := mem_derivedGeneratorFinset_iff_prime.mpr ⟨hl,hp⟩
  have hv : p^(Nat.log p Y) ∣ towerCap Y :=
    dvd_prod_of_mem _ hmem
  have h := Finsupp.le_def.mp ((Nat.factorization_le_iff_dvd
    (pow_ne_zero _ hp.ne_zero) (tower_pos Y).ne').mpr hv) p
  simpa [Nat.factorization_pow,hp.factorization_self] using h

theorem prefix_one {p V : ℕ} (hp : Nat.Prime p) (hl : p ≤ V) :
    1 ≤ (primorialUpTo V).factorization p := by
  rw [← hp.dvd_iff_one_le_factorization (Nat.ne_of_gt (primorialUpTo_pos V))]
  exact dvd_prod_of_mem id (mem_derivedGeneratorFinset_iff_prime.mpr ⟨hl,hp⟩)

/-- The full 1 to 5 plateau of the earlier crest covers a distinct
band. The six-edge source never needs this reserve. -/
theorem recycled_one {p Y : ℕ} (hp : Nat.Prime p) (hs : Y.sqrt < p)
    (hl : p ≤ Y / 7) (hh : Y / 42 < p) :
    1 ≤ (crestValue (Y/7)).factorization p := by
  have h6 : Y/7/6 < p := by rw [Nat.div_div_eq_div_mul]; exact hh
  have he := crest_middle_vanishes hp.pos hl h6 le_rfl
  apply Nat.cast_le (α := ℤ) |>.mp
  rw [crest_single_rung hp ((Nat.div_le_self _ _).trans_lt (Nat.sqrt_lt.mp hs)),
      he,Nat.div_self hp.pos]
  norm_num [crest30]

/-- Factor-by-factor necessary condition for an empty interval.
The upper power source, recycled crest and earlier prefix are separated. -/
theorem dead_demand_dvd {X Y : ℕ} (hxy : X ≤ Y)
    (hd : ∀ r, X < r → r ≤ Y → ¬ Nat.Prime r) :
    crestValue Y ∣ crestValue X * towerCap Y * crestValue (Y/7) * primorialUpTo (Y/42) := by
  have ha := (crest_pos X).ne'
  have hb := (tower_pos Y).ne'
  have hc := (crest_pos (Y/7)).ne'
  have he := Nat.ne_of_gt (primorialUpTo_pos (Y/42))
  have hf := Nat.mul_ne_zero ha hb
  have hg := Nat.mul_ne_zero hf hc
  rw [← Nat.factorization_le_iff_dvd (crest_pos Y).ne' (Nat.mul_ne_zero hg he),
      Nat.factorization_mul hg he,Nat.factorization_mul hf hc,Nat.factorization_mul ha hb,
      Finsupp.le_def]
  intro p
  simp only [Finsupp.add_apply]
  by_cases hp : p.Prime
  · rcases le_or_gt p Y.sqrt with hs|hs
    · exact ((crest_height_cap Y hp).trans (height_in_tower hp hs)).trans
        ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    rcases lt_or_ge (Y/7) p with hv|hv
    · have h := dead_crest_lock hxy hp hv (Nat.sqrt_lt.mp hs) hd
      exact h.trans ((Nat.le_add_right _ _).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    have hlog : Nat.log p Y = 1 :=
      Nat.log_eq_one_iff.mpr ⟨Nat.sqrt_lt.mp hs,hp.one_lt,hv.trans (Nat.div_le_self _ _)⟩
    have hle := (crest_height_cap Y hp).trans hlog.le
    rcases le_or_gt p (Y/42) with hh|hh
    · exact hle.trans ((prefix_one hp hh).trans (Nat.le_add_left _ _))
    · exact hle.trans ((recycled_one hp hs hv hh).trans
        ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

theorem dead_demand {X Y : ℕ} (hxy : X ≤ Y) (hy : 0 < Y)
    (hd : ∀ r, X < r → r ≤ Y → ¬ Nat.Prime r) :
    crestValue Y ≤ crestValue X * Y^Y.sqrt * crestValue (Y/7) * 4^(Y/42) := by
  have hm := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (crest_pos X)
    (tower_pos Y)) (crest_pos (Y/7))) (primorialUpTo_pos (Y/42))
  exact (Nat.le_of_dvd hm (dead_demand_dvd hxy hd)).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (tower_limit hy)))
      (odd_primorial_le_four_pow _))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
