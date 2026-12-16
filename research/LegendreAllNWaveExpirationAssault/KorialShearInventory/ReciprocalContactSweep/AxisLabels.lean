import ContactSplit
import SourceWindow
import SignedPolarity
import SourceBalance
import AxisBound
import Goldbach.Research.LegendreBilateralRead.ReciprocalTensorClip
import Goldbach.Research.JhObstruction.JhBoard
import Goldbach.Research.JhObstruction.JhM6Frontier
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave
variable {n t k W L U P V A : ℕ}

theorem axis_contact_exact {p : ℕ} (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2)
    (hp : p ∈ windowLabels n t) :
    let W := genPrimorial n
    let L := t*W-1
    let U := (t+2)*W-1
    (contactCard n t p:ℚ) = ∑ u ∈ Ioc (L/p) (U/p) with u.Coprime W, (1:ℚ) := by
  intro W L U
  have hc : p.Coprime W := (window_clear hn hp 1).2.1
  have h0 := (window_clear hn hp 1).1
  have hw : 0 < W := Nat.two_pos.trans_le (genPrimorial_two_le _)
  have hl : 0 < t*W := Nat.mul_pos (mem_Icc.mp (mem_filter.mp ht).1).1 hw
  have hu : 0 < (t+2)*W := by positivity
  have es := Nat.sub_add_cancel hl
  have eu := Nat.sub_add_cancel hu
  have he : (board W t 2).filter (p ∣ ·) =
      ((Ioc L U).filter (p ∣ ·)).filter (fun x => x.Coprime W) := by
    ext x
    have a : L < x ↔ t*W ≤ x := by
      unfold L
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    have b : x ≤ U ↔ x < (t+2)*W := by
      unfold U
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    simp only [board,spanW,mem_filter,mem_Ico,mem_Ioc,a,b]
    tauto
  change (((board W t 2).filter (p ∣ ·)).card:ℚ) = _
  rw [he,← sum_boole, shear_sum L U h0,sum_filter]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : u.Coprime W
  · rw [ite_eq_left h,ite_eq_left (Nat.coprime_mul_iff_left.mpr ⟨hc,h⟩)]
  · rw [ite_eq_right h,ite_eq_right (fun a => h (Nat.coprime_mul_iff_left.mp a).2)]

theorem contact_total (ht : t ∈ freshGaps n 2) :
    (sourceSum n t:ℚ) + 2*((genPrimorial n).totient:ℚ) =
      ∑ p ∈ windowLabels n t, (contactCard n t p:ℚ) := by
  rw [source_split ht,innerLabels,outerContacts,Nat.cast_sum]
  conv_rhs => rw [← sum_filter_add_sum_filter_not _ (· ≤ (Park01Legendre942.scanY n 2)^2)]
  simp only [not_le]

theorem axial_paid_total (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2) (P : ℕ) :
    let W := genPrimorial n
    (sourceSum n t:ℚ) + 2*(W.totient:ℚ) ≤
      2*W.totient*sourceRate n t + 2^(n+1)*P +
        axialContacts W (t*W-1) ((t+2)*W-1) P (t*W).sqrt := by
  intro W
  rw [contact_total ht,← sum_filter_add_sum_filter_not (windowLabels n t) (· ≤ P)]
  apply add_le_add
  · let D := (windowLabels n t).filter (· ≤ P)
    have hD : D ⊆ Icc 1 P := by
      intro p hp
      exact mem_Icc.mpr ⟨(window_clear hn (mem_filter.mp hp).1 1).1,(mem_filter.mp hp).2⟩
    have hc : D.card ≤ P := by simpa using card_le_card hD
    refine (sum_le_sum (fun p hp => sub_le_iff_le_add'.mp
      (abs_le.mp (contact_period hn ht (mem_filter.mp hp).1)).2)).trans ?_
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_comm _ ((2:ℚ)^(n+1))]
    exact add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun _ _ _ => by positivity)) (by positivity))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (by positivity))
  · have hs : ((windowLabels n t).filter fun p => ¬p ≤ P) ⊆
        (Ioc P (t*W).sqrt).filter Nat.Prime := by
      intro p hp
      obtain ⟨h,hp⟩ := mem_filter.mp hp
      have hq := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_not_ge hp,(mem_Icc.mp hq.1).2⟩,hq.2⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ =>
      sum_nonneg (fun _ _ => zero_le_one)))
    exact sum_le_sum fun _ hp => (axis_contact_exact hn ht (mem_filter.mp hp).1).le

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
