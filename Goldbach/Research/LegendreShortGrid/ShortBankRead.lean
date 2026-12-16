import Goldbach.Research.LegendreShortGrid.ShortOwnerCrossing
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreBilateralRead.GridTurnCells

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open CubicRSCTrapezoidGrammar
variable {N b z x p : ℕ}

/-- One is the empty register. Neither this read nor its successor scans a label above z. -/
def lowerRead (z x : ℕ) :=
  let S := (pulseBank z).filter (· ∣ x)
  if h : S.Nonempty then S.min' h else 1

theorem lower_read_exact (hx : 1 < x) :
    lowerRead z x = if x.minFac ≤ z then x.minFac else 1 := by
  let S := (pulseBank z).filter (· ∣ x)
  have hp := Nat.minFac_prime hx.ne'
  have h (p : ℕ) (hd : p ∈ S) : x.minFac ≤ p ∧ p ≤ z := by
    obtain ⟨hi,d⟩ := mem_filter.mp hd
    obtain ⟨hs,hu⟩ := mem_Icc.mp (mem_filter.mp hi).1
    exact ⟨Nat.minFac_le_of_dvd hs d,hu⟩
  by_cases hu : x.minFac ≤ z
  · have hm : x.minFac ∈ S :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hu⟩,hp⟩,Nat.minFac_dvd _⟩
    have he := (show S.Nonempty from ⟨_,hm⟩)
    dsimp only [lowerRead]
    rw [dite_eq_left he,ite_eq_left hu]
    exact le_antisymm (min'_le _ _ hm) (h _ (min'_mem S he)).1
  have he : ¬S.Nonempty := fun ⟨p,hd⟩ => hu ((h p hd).1.trans (h p hd).2)
  dsimp only [lowerRead]
  rw [dite_eq_right he,ite_eq_right hu]

def bankCross (N x : ℕ) : Prop :=
  let a := lowerRead (gridRoot N) x
  let q := lowerRead (gridRoot N) (x/a)
  1 < a ∧ a < q ∧ q < x/a/q ∧ N < a*q

instance bankCrossDecision (N x : ℕ) : Decidable (bankCross N x) := by
  unfold bankCross
  infer_instance

theorem bank_cross_exact (hx : x ∈ headRows N b) :
    bankCross N x ↔ ownerCross N x := by
  obtain ⟨hl,_⟩ := mem_Ioc.mp (mem_filter.mp hx).1
  have h1 : 1 < x := by nlinarith only [hl, (mem_Ioc.mp (mem_filter.mp hx).1).2]
  have hp := Nat.minFac_prime h1.ne'
  change bankCross N x ↔ (x/x.minFac).minFac ≤ gridRoot N ∧
    x.minFac < (x/x.minFac).minFac ∧
    (x/x.minFac).minFac < x/x.minFac/(x/x.minFac).minFac ∧
    N < x.minFac*(x/x.minFac).minFac
  dsimp only [bankCross]
  rw [lower_read_exact h1]
  by_cases hz : x.minFac ≤ gridRoot N
  · have hv : 1 < x / x.minFac := by
      apply lt_of_not_ge
      intro he
      have h := Nat.mul_le_mul_left x.minFac he
      rw [Nat.mul_div_cancel' (Nat.minFac_dvd _),mul_one] at h
      exact (by nlinarith only [hl] : N < x).not_ge (h.trans (hz.trans (grid_root_le _)))
    rw [ite_eq_left hz,lower_read_exact hv]
    split <;> simp_all only [hp.one_lt,true_and,false_and,not_lt_of_ge hp.one_lt.le]
  rw [ite_eq_right hz]
  have hn : ¬ ((x / x.minFac).minFac ≤ gridRoot N ∧
      x.minFac < (x / x.minFac).minFac ∧
      (x / x.minFac).minFac < x / x.minFac / (x / x.minFac).minFac ∧
      N < x.minFac * (x / x.minFac).minFac) := fun h => hz (h.2.1.le.trans h.1)
  simp [hn]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
