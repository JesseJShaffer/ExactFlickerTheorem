import Goldbach.Research.PairedContinuation.WitnessCommonPivots
import Goldbach.Research.PairedContinuation.SemiprimeWitnessBranches

/-! Simultaneous incoming P-ven clocks on arbitrary shared earlier arms. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WitnessReturn

open FlickerWaveform.Evolution.PnPlusOneFlickerEvolution (PnPlusOneEvolutionStep uniqueStruckCopyIndex)
open FlickerWaveform.PrimeFlicker_Definitions (clockPeriod clockPhaseNat_lt_period)
open ProofPathChecks.FactorTransferClocks (root)

/-- Count distinct raw incoming strikes as the target travels by 2W. -/
theorem shared_child_count (s : PnPlusOneEvolutionStep) {E : ℕ} (Y : Finset ℕ)
    (fit : ∀ y ∈ Y, y ≤ E) (odd : s.p_next%2=1) :
    ((Finset.range s.p_next).filter fun k => ∃ y ∈ Y, s.p_next ∣ E+2*k*s.W_n-y).card =
      (Y.image fun y => root s (E-y)).card := by
  let struck := (Finset.range s.p_next).filter fun k => ∃ y ∈ Y, s.p_next ∣ E+2*k*s.W_n-y
  let phases := Y.image fun y => root s (E-y)
  have clock (k y : ℕ) (hy : y ∈ Y) :=
    (return_child_clocks s (Nat.le_refl y) (fit y hy) k).1
  have root_lt (n : ℕ) : root s n < s.p_next := by
    have hc := (s.hp_next.coprime_iff_not_dvd.mpr s.h_not_dvd).symm
    simpa [root,uniqueStruckCopyIndex,clockPeriod,hc.gcd_eq_one]
      using clockPhaseNat_lt_period (A := s.W_n) (n : ℤ) s.hp_next.pos
  change struck.card=phases.card
  apply Finset.card_bij (fun k _ => (2*k)%s.p_next)
  · intro k hk
    obtain ⟨_,y,hy,hd⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_image.mpr ⟨y,hy,((clock k y hy).mp hd).symm⟩
  · intro k hk l hl same
    have j := Nat.mod_lt (2*k) s.hp_next.pos
    exact (doubled_child_lift odd j).unique ⟨Finset.mem_range.mp (Finset.mem_filter.mp hk).1,rfl⟩
      ⟨Finset.mem_range.mp (Finset.mem_filter.mp hl).1,same.symm⟩
  · intro j hj
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨k,⟨hk,heq⟩,_⟩ := doubled_child_lift odd (root_lt (E-y))
    exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk,y,hy,(clock k y hy).mpr heq⟩,heq⟩

/-- At least q-|Y| of the q children clear all the specified returned partners for this source. -/
theorem shared_clear_children (s : PnPlusOneEvolutionStep) {E : ℕ} (Y : Finset ℕ)
    (fit : ∀ y ∈ Y, y ≤ E) (odd : s.p_next%2=1) :
    s.p_next-Y.card ≤ ((Finset.range s.p_next).filter fun k => ∀ y ∈ Y,
      ¬ s.p_next ∣ E+2*k*s.W_n-y).card := by
  have count := shared_child_count s Y fit odd
  have cap : (Y.image fun y => root s (E-y)).card ≤ Y.card := Finset.card_image_le
  have split := Finset.card_filter_add_card_filter_not (s := Finset.range s.p_next)
    (fun k => ∃ y ∈ Y, s.p_next ∣ E+2*k*s.W_n-y)
  simp only [not_exists,not_and,Finset.card_range] at split
  apply Nat.sub_le_of_le_add
  rw [Nat.add_comm]
  exact split.symm.le.trans (Nat.add_le_add_right (count ▸ cap) _)

/-- At every prescribed copy, two old centers with different incoming residues
cannot both lose their opposite arms to that same prime. -/
theorem centers_distinct_phase_escape (s : PnPlusOneEvolutionStep) {x F G E : ℕ}
    (hx : x ≤ F) (hfg : F ≤ G) (hg : G ≤ E) (different : ¬ s.p_next ∣ G-F) (k : ℕ) :
    ¬ s.p_next ∣ E+2*k*s.W_n-(F-x) ∨ ¬ s.p_next ∣ E+2*k*s.W_n-(G-x) := by
  by_contra! both
  have hGx : G-x ≤ E+2*k*s.W_n :=
    Nat.le_trans (Nat.sub_le G x) (Nat.le_trans hg (Nat.le_add_right E _))
  have hFx : F-x ≤ E+2*k*s.W_n :=
    Nat.le_trans (Nat.sub_le_sub_right hfg x) hGx
  have hGF : (G-F)+(F-x)=G-x :=
    Nat.add_right_cancel (by
      rw [Nat.add_assoc, Nat.sub_add_cancel hx, Nat.sub_add_cancel hfg,
        Nat.sub_add_cancel (hx.trans hfg)])
  have eqn : (E+2*k*s.W_n-(G-x))+(G-F)=E+2*k*s.W_n-(F-x) :=
    Nat.add_right_cancel (by
      rw [Nat.add_assoc, hGF, Nat.sub_add_cancel hGx, Nat.sub_add_cancel hFx])
  exact different ((Nat.dvd_add_right both.2).mp (eqn ▸ both.1))

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WitnessReturn
