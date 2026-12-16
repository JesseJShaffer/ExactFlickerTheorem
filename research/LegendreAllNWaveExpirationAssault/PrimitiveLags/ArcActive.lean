import ArcGrid
import ArcColumns
import DilatedSheet

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N H K p t : ℕ}

/-- A row pays rounding only for a prime that hits an actual pair of coordinates. -/
def arcActive (N t K : ℕ) := (arcSources (N-t)).filter fun p => (arcShaft N t K p).Nonempty

theorem active_row_cost (ht : t < N) (K : ℕ) :
    K ≤ (arcLive N t K).card + (arcActive N t K).card +
      ∑ p ∈ arcSources (N-t), K/p := by
  let A := arcActive N t K
  have hb := Nat.sub_pos_of_lt ht
  have hs : range K ⊆ arcLive N t K ∪ A.biUnion (arcShaft N t K) := by
    intro i hi
    rw [mem_union,arcLive,mem_filter]
    by_cases ha : (arcPoint N t i).1.Coprime (arcPoint N t i).2
    · exact Or.inl ⟨hi,ha⟩
    obtain ⟨p,hp,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp ha
    have hn : p ≠ 2 := by
      rintro rfl
      have h : (arcStart N (N-t)+2*i+(N-t))%2=0 := Nat.mod_eq_zero_of_dvd (dvd_add h1 h2)
      rw [arc_step_odd] at h
      contradiction
    have hh : i ∈ arcShaft N t K p := mem_filter.mpr ⟨hi,h1⟩
    exact Or.inr (mem_biUnion.mpr ⟨p,mem_filter.mpr
      ⟨(arc_source_mem hb).mpr ⟨hn,hp,h2⟩,i,hh⟩,hh⟩)
  have h : (A.biUnion (arcShaft N t K)).card ≤ ∑ p ∈ A, (K/p+1) := by
    refine card_biUnion_le.trans (sum_le_sum fun p hp => ?_)
    obtain ⟨hn,hr,_⟩ := (arc_source_mem hb).mp (mem_filter.mp hp).1
    exact arc_shaft_count (hr.odd_of_ne_two hn)
  have he : (∑ p ∈ A, K/p) ≤ ∑ p ∈ arcSources (N-t), K/p :=
    sum_le_sum_of_subset (filter_subset ..)
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at h
  have h1 := (card_range K).symm.le.trans ((card_le_card hs).trans (card_union_le ..))
  change K ≤ _ + A.card + _
  linarith only [he,h1,h]

theorem active_tall (ht : t < N) (K : ℕ) :
    ((arcActive N t K).filter fun p => N < p*p).card ≤ 1 := by
  rw [card_le_one]
  intro p hp q hq
  have hb := Nat.sub_pos_of_lt ht
  obtain ⟨_,h1,h2⟩ := (arc_source_mem hb).mp (mem_filter.mp (mem_filter.mp hp).1).1
  obtain ⟨_,h3,h4⟩ := (arc_source_mem hb).mp (mem_filter.mp (mem_filter.mp hq).1).1
  by_contra hn
  have hm := (Nat.le_of_dvd hb (((Nat.coprime_primes h1 h3).mpr hn).mul_dvd_of_dvd_of_dvd h2 h4)).trans
    (Nat.sub_le ..)
  rcases le_total p q with h|h
  · exact (mem_filter.mp hp).2.not_ge ((Nat.mul_le_mul_left p h).trans hm)
  exact (mem_filter.mp hq).2.not_ge ((Nat.mul_le_mul_right q h).trans hm)

theorem active_sheet_count (hh : H ≤ N) (hg : 8*K^2*H ≤ N) (p : ℕ) :
    ((range H).filter fun t => p ∈ arcActive N t K).card ≤ (dilatedSheet N p).card := by
  apply card_le_card_of_surjOn (fun z : ℕ × ℕ => N-z.2)
  intro t ht
  obtain ⟨ht,hp⟩ := mem_filter.mp ht
  have ht' := (mem_range.mp ht).trans_le hh
  obtain ⟨hb,i,hi⟩ := mem_filter.mp hp
  obtain ⟨ha,hp⟩ := mem_filter.mp hi
  obtain ⟨he,_,hl,_⟩ := arc_grid (mem_range.mp ht) (mem_range.mp ha) hg
  have hu : (arcPoint N t i).2 ≤ N := Nat.sub_le ..
  refine ⟨arcPoint N t i,mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr
    (Nat.lt_succ_of_le (hl.le.trans hu)),mem_range.mpr (Nat.lt_succ_of_le hu)⟩,hl,he,hp,
    ((arc_source_mem (Nat.sub_pos_of_lt ht')).mp hb).2.2⟩,?_⟩
  exact Nat.sub_sub_self ht'.le

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
