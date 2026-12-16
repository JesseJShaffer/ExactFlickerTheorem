import ArcGrid
import ExactSpecies.PrimeEX.DehydratingPrimeEx
import LimitsAndBounds.GPFownershipRules

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset ExactSpecies.PrimeEX.DehydratingPrimeEx LimitsAndBounds.GPFownershipRules
variable {N H K p t : ℕ}

theorem arc_phase_count {I : Finset ℕ} (hi : I ⊆ range K)
    (hc : ∀ i ∈ I, ∀ j ∈ I, i ≡ j [MOD p]) :
    I.card ≤ K/p+1 := by
  rw [← card_range (K/p+1)]
  refine card_le_card_of_injOn (fun i => i/p) (fun i h => mem_range.mpr
    (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (hi h)).le))) ?_
  intro i hu j hv he
  change i/p=j/p at he
  have hm : i%p=j%p := hc i hu j hv
  exact (Nat.div_add_mod i p).symm.trans (by rw [he,hm,Nat.div_add_mod])

theorem arc_column_count (hh : H ≤ N) (p : ℕ) :
    ((range H).filter fun t => p ∣ N-t).card ≤ H/p+1 := by
  have he (t : ℕ) (ht : t ∈ (range H).filter fun t => p ∣ N-t) : t ≡ N [MOD p] :=
    (Nat.modEq_iff_dvd' ((mem_range.mp (mem_filter.mp ht).1).le.trans hh)).mpr
      (mem_filter.mp ht).2
  exact arc_phase_count (filter_subset ..) (fun i hi j hj => (he i hi).trans (he j hj).symm)

def arcShaft (N t K p : ℕ) := (range K).filter fun i => p ∣ (arcPoint N t i).1

theorem arc_shaft_count (hp : Odd p) :
    (arcShaft N t K p).card ≤ K/p+1 := by
  have he (i : ℕ) (hi : i ∈ arcShaft N t K p) :
      arcStart N (N-t)+2*i ≡ 0 [MOD p] :=
    Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hi).2
  refine arc_phase_count (filter_subset ..) (fun i hi j hj => ?_)
  exact Nat.ModEq.cancel_left_of_coprime (Nat.coprime_two_right.mpr hp)
    (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) ((he i hi).trans (he j hj).symm))

def arcSources (b : ℕ) := (primeSupportFinset b).erase 2

theorem arc_source_mem {b : ℕ} (hb : 0 < b) :
    p ∈ arcSources b ↔ p ≠ 2 ∧ p.Prime ∧ p ∣ b := by
  rw [arcSources,mem_erase,mem_primeSupportFinset_iff hb]

theorem arc_source_loss (ht : t < N) :
    K ≤ (arcLive N t K).card + (arcSources (N-t)).card +
      ∑ p ∈ arcSources (N-t), K/p := by
  let J := arcSources (N-t)
  have hb := Nat.sub_pos_of_lt ht
  have he : range K ⊆ arcLive N t K ∪ J.biUnion (arcShaft N t K) := by
    intro i hi
    rw [mem_union,arcLive,mem_filter]
    by_cases hc : (arcPoint N t i).1.Coprime (arcPoint N t i).2
    · exact Or.inl ⟨hi,hc⟩
    obtain ⟨p,hp,ha,hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hn : p ≠ 2 := by
      rintro rfl
      have h : (arcStart N (N-t)+2*i+(N-t))%2=0 := Nat.mod_eq_zero_of_dvd (dvd_add ha hd)
      rw [arc_step_odd] at h
      contradiction
    exact Or.inr (mem_biUnion.mpr ⟨p,(arc_source_mem hb).mpr ⟨hn,hp,hd⟩,
      mem_filter.mpr ⟨hi,ha⟩⟩)
  have hu : (J.biUnion (arcShaft N t K)).card ≤ ∑ p ∈ J, (K/p+1) := by
    refine card_biUnion_le.trans (sum_le_sum fun p h => ?_)
    obtain ⟨hn,hp,_⟩ := (arc_source_mem hb).mp h
    exact arc_shaft_count (hp.odd_of_ne_two hn)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,add_comm] at hu
  rw [add_assoc]
  exact (card_range K).symm.le.trans ((card_le_card he).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left hu _)))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
