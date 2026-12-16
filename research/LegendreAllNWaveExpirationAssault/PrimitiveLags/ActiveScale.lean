import ArcActive
import ArcColumns
import DilatedSheet
import LagBands

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N H K L : ℕ}

theorem active_scale_rungs (H j : ℕ) :
    (∑ p ∈ range (2^j), H/p) ≤ j*H := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,mul_two,sum_range_add]
    have h : (∑ p ∈ range (2^j), H/(2^j+p)) ≤ ∑ _ ∈ range (2^j), H/2^j :=
      sum_le_sum fun p _ => Nat.div_le_div_left (Nat.le_add_right ..) (by positivity)
    rw [sum_const,card_range,smul_eq_mul] at h
    linarith only [ih,h,Nat.mul_div_le H (2^j)]

theorem active_columns (N H K : ℕ) (S : Finset ℕ) :
    (∑ t ∈ range H, ((arcActive N t K) ∩ S).card) =
      ∑ p ∈ S, ((range H).filter fun t => p ∈ arcActive N t K).card := by
  simp_rw [inter_comm (arcActive _ _ _),←filter_mem_eq_inter,card_filter]
  exact sum_comm

theorem active_lower (hh : H ≤ N) (K j : ℕ) :
    (∑ t ∈ range H, ((arcActive N t K) ∩ range (2^j)).card) ≤ j*H+2^j := by
  rw [active_columns]
  have h : (∑ p ∈ range (2^j), ((range H).filter fun t => p ∈ arcActive N t K).card) ≤
      ∑ p ∈ range (2^j), (H/p+1) := by
    refine sum_le_sum fun p _ => le_trans (card_le_card ?_) (arc_column_count hh p)
    intro t ht
    obtain ⟨ht,hp⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨ht,((arc_source_mem (Nat.sub_pos_of_lt ((mem_range.mp ht).trans_le hh))).mp
      (mem_filter.mp hp).1).2.2⟩
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,card_range] at h
  exact h.trans (Nat.add_le_add_right (active_scale_rungs H j) _)

def activeMiddle (N L : ℕ) := (Icc (L^3) N).filter (fun p => p*p ≤ N)

theorem active_middle_total (hh : H ≤ N) (hg : 8*K^2*H ≤ N) (hl : 2 ≤ L) :
    L * (∑ t ∈ range H, ((arcActive N t K) ∩ activeMiddle N L).card) ≤ 80*N := by
  rw [active_columns]
  refine (Nat.mul_le_mul_left L (sum_le_sum (fun p _ => active_sheet_count hh hg p))).trans
    (lag_tail_total hl _ ?_)
  intro p hp
  obtain ⟨h,g⟩ := mem_filter.mp hp
  exact ⟨(mem_Icc.mp h).1,g⟩

theorem active_bands (hh : H ≤ N) (K L : ℕ) :
    (∑ t ∈ range H, (arcActive N t K).card) ≤
      (∑ t ∈ range H, ((arcActive N t K) ∩ range (L^3)).card) +
      (∑ t ∈ range H, ((arcActive N t K) ∩ activeMiddle N L).card) + H := by
  have hone : H = ∑ _ ∈ range H, (1:ℕ) := by simp
  conv_rhs => rhs; rw [hone]
  rw [←sum_add_distrib,←sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  have ht' := (mem_range.mp ht).trans_le hh
  let A := arcActive N t K
  have h : A ⊆ (A ∩ range (L^3)) ∪ (A ∩ activeMiddle N L) ∪ A.filter fun p => N < p*p := by
    intro p hp
    rw [mem_union,mem_union]
    by_cases hb : N < p*p
    · exact Or.inr (mem_filter.mpr ⟨hp,hb⟩)
    left
    rcases lt_or_ge p (L^3) with hd|hd
    · exact Or.inl (mem_inter.mpr ⟨hp,mem_range.mpr hd⟩)
    have hm := ((arc_source_mem (Nat.sub_pos_of_lt ht')).mp (mem_filter.mp hp).1).2.2
    exact Or.inr (mem_inter.mpr ⟨hp,mem_filter.mpr ⟨mem_Icc.mpr
      ⟨hd,(Nat.le_of_dvd (Nat.sub_pos_of_lt ht') hm).trans (Nat.sub_le ..)⟩,le_of_not_gt hb⟩⟩)
  exact (card_le_card h).trans ((card_union_le ..).trans (Nat.add_le_add
    (card_union_le ..) (active_tall ht' K)))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
