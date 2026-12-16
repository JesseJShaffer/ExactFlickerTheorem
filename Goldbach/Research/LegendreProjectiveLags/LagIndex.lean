import Goldbach.Research.LegendreProjectiveLags.LagTranspose
import Goldbach.Research.LegendreProjectiveLags.ChartSpacing
import Goldbach.Research.LegendreProjectiveLags.ContactGram
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
variable {N b t p x y k P L : ℕ}

def lagTimes (N : ℕ) := Ioc 0 (N.sqrt/2)

def lagStep (t p k : ℕ) := p * chartPeriod t * k

theorem period_four (t : ℕ) : 4 ≤ chartPeriod t := by
  unfold chartPeriod
  split <;> norm_num

theorem lag_index (hp : p ∈ gapPrimes N.sqrt N) (hx : x ∈ markedChart N t p)
    (hy : y ∈ markedChart N t p) (h : x<y) :
    let k := (y-x)/(p*chartPeriod t)
    k ∈ lagTimes N ∧ y=x+lagStep t p k ∧ lagStep t p k < 2*N := by
  obtain ⟨ha,hd⟩ := mem_filter.mp hx
  obtain ⟨hb,he⟩ := mem_filter.mp hy
  obtain ⟨hi,hp'⟩ := mem_filter.mp hp
  have hsp := (mem_Ioc.mp hi).1
  have hv := (chart_lag_bound ha hb h).1
  have hg := (shared_source_eq ha hb h.ne hp').mp ⟨hd,he⟩
  rw [←hg] at hv
  intro k
  have hk : lagStep t p k = y-x := Nat.mul_div_cancel' hv
  have hlo := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1).1
  have hhi := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hb).1).1).1).2
  have ht : lagStep t p k < 2*N := by rw [hk]; linarith only [hlo,hhi,Nat.sub_add_cancel h.le]
  refine ⟨mem_Ioc.mpr ⟨?_,(Nat.le_div_iff_mul_le Nat.two_pos).mpr ?_⟩,
    (Nat.sub_eq_iff_eq_add' h.le).mp hk.symm, ht⟩
  · exact Nat.pos_of_mul_pos_left (show 0 < p * chartPeriod t * k from
      (Nat.sub_pos_of_lt h).trans_eq hk.symm)
  by_contra! he'
  have hN := Nat.lt_succ_sqrt N
  have hv' := Nat.mul_le_mul hsp he'
  unfold lagStep at ht
  linarith only [hN,hv',ht,Nat.mul_le_mul_left (p*k) (period_four t)]

theorem lag_start_unique (hp : 0 < p) (t k x : ℕ) :
    (x+lagStep t p k-x)/(p*chartPeriod t)=k := by
  rw [Nat.add_sub_cancel_left,lagStep,Nat.mul_div_cancel_left]
  exact Nat.mul_pos hp ((by norm_num : 0 < 4).trans_le (period_four t))

theorem lag_expires (hp : p ∈ gapPrimes N.sqrt N) (hx : x ∈ markedChart N t p)
    (hy : y ∈ markedChart N t p) (h : 2*N ≤ p*chartPeriod t) : x=y := by
  have hm (a b : ℕ) (ha : a ∈ markedChart N t p) (hb : b ∈ markedChart N t p)
      (hab : a < b) : False := by
    obtain ⟨hv,_,hu⟩ := lag_index hp ha hb hab
    exact hu.not_ge (h.trans (Nat.le_mul_of_pos_right _ (mem_Ioc.mp hv).1))
  exact le_antisymm (le_of_not_gt (hm _ _ hy hx)) (le_of_not_gt (hm _ _ hx hy))

/-- Both ends have the same owner. After dividing it out, the shifted
cofactors have disjoint prime supports. -/
theorem lag_cofactor_lock (hp : p.Prime) (hx : x ∈ markedChart N t p)
    (hy : x + lagStep t p k ∈ markedChart N t p) (hk : 0<k) :
    let u := x/p
    let v := u + chartPeriod t*k
    x = p*u ∧ x+lagStep t p k = p*v ∧ u.Coprime v ∧ p*(v-u) < 2*N := by
  intro u v
  have he : x = p*u := (Nat.mul_div_cancel' (mem_filter.mp hx).2).symm
  have hg : x+lagStep t p k = p*v := by
    unfold v lagStep
    rw [mul_add,←mul_assoc,←he]
  have hi : u<v := Nat.lt_add_of_pos_right
    (Nat.mul_pos (lt_of_lt_of_le (by norm_num : 0<4) (period_four t)) hk)
  have h1 := (mem_filter.mp hx).1
  have h2 := (mem_filter.mp hy).1
  rw [he] at h1
  rw [hg] at h2
  have hh := lag_cofactor_pair h1 h2 hp hi
  exact ⟨he,hg,hh.1,hh.2.2⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
