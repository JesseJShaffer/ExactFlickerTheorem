import Goldbach.Research.LegendreGammaSigns.SlopeGrid
import Goldbach.Research.LegendreGammaSigns.AffineSlope
import Goldbach.Research.LegendreGammaCrossing.InertForm

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
variable {p : ℕ} {k : ℤ}

/-- A prime that fires a primitive chart has a generator on that very chart.
Both signs of the last form are retained. -/
def normPivot (p : ℕ) (k a b : ℤ) := (a^2+k*b^2).natAbs = p

theorem pivot_third {u v : ℤ} (h : u^2+3*v^2=3*p) :
    ∃ a b, normPivot p 3 a b := by
  have hd : (3:ℤ) ∣ u^2 := ⟨p-v^2, by linarith⟩
  obtain ⟨w,rfl⟩ := (show Prime (3:ℤ) by norm_num).dvd_of_dvd_pow hd
  refine ⟨v,w,?_⟩
  unfold normPivot
  rw [show v^2+3*w^2=p by linarith,Int.natAbs_natCast]

theorem pivot_half {u v : ℤ} (h : u^2-3*v^2= -2*p) :
    ∃ a b, normPivot p (-3) a b := by
  have he : 2 ∣ (u+v)^2 := ⟨u*v+2*v^2-p,by linarith⟩
  obtain ⟨w,hw⟩ := (show Prime (2:ℤ) by norm_num).dvd_of_dvd_pow he
  have hu : u=2*w-v := by linarith
  rw [hu] at h
  refine ⟨w+v,w,?_⟩
  unfold normPivot
  rw [show (w+v)^2+ -3*w^2=p by linarith,Int.natAbs_natCast]

theorem pivot_even_impossible {u v : ℤ} (h : u^2+3*v^2=2*p) (hp : p.Prime) (hg : 3<p) :
    False := by
  have he : 2 ∣ (u+v)^2 := ⟨u*v-v^2+p,by linarith⟩
  obtain ⟨w,hw⟩ := (show Prime (2:ℤ) by norm_num).dvd_of_dvd_pow he
  rw [show u=2*w-v by linarith] at h
  have hd : (2:ℤ) ∣ (p:ℤ) := ⟨w^2-w*v+v^2,by linarith⟩
  rcases (Nat.dvd_prime hp).mp (by exact_mod_cast hd : 2 ∣ p) with h1|h1 <;> linarith

theorem pivot_exists (hp : p.Prime) (hg : 3 < p) (hk : k=1 ∨ k=3 ∨ k= -3)
    (h : slopeHit k p) : ∃ a b, normPivot p k a b := by
  obtain ⟨u,v,h0,ha,hb,⟨m,hm⟩,_⟩ :=
    slope_grid h (by simpa [sq] using prime_root_strict hp) (Nat.lt_succ_sqrt' p)
  have hu : u^2 < (p:ℤ) := by simpa only [Nat.cast_pow,Int.natAbs_sq] using
    (show (u.natAbs^2:ℕ) < (p:ℤ) by exact_mod_cast ha)
  have hv : v^2 < (p:ℤ) := by simpa only [Nat.cast_pow,Int.natAbs_sq] using
    (show (v.natAbs^2:ℕ) < (p:ℤ) by exact_mod_cast hb)
  have hp0 : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  have hn : u≠0 ∨ v≠0 := or_iff_not_imp_left.mpr fun h1 h2 => h0 (Prod.ext (not_not.mp h1) h2)
  have ht (h1 : m=1 ∨ m= -1) : ∃ a b, normPivot p k a b := by
    refine ⟨u,v,?_⟩
    unfold normPivot
    rcases h1 with rfl|rfl <;> simp [hm]
  rcases hk with rfl|rfl|rfl
  · apply ht
    left
    have ha : 0 < u^2+v^2 := by
      rcases hn with h|h <;> nlinarith [sq_pos_of_ne_zero h]
    apply le_antisymm
    · by_contra! he
      nlinarith [mul_le_mul_of_nonneg_left (show 2≤m by linarith) hp0.le]
    by_contra! he
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hp0.le (show m≤0 by linarith)]
  · have ha : 0 < u^2+3*v^2 := by
      rcases hn with h|h <;> nlinarith [sq_pos_of_ne_zero h]
    have hl : 0 < m := by
      by_contra! he
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hp0.le he]
    have hh : m < 4 := by
      by_contra! he
      nlinarith [mul_le_mul_of_nonneg_left he hp0.le]
    interval_cases m
    · exact ht (Or.inl rfl)
    · exact False.elim (pivot_even_impossible (by linarith only [hm] : u^2+3*v^2=2*p) hp hg)
    exact pivot_third (by linarith only [hm] : u^2+3*v^2=3*p)
  have hl : -3 < m := by
    by_contra! he
    nlinarith [mul_le_mul_of_nonneg_left he hp0.le]
  have hh : m < 1 := by
    by_contra! he
    nlinarith [mul_le_mul_of_nonneg_left he hp0.le]
  interval_cases m
  · exact pivot_half (by linarith only [hm] : u^2-3*v^2= -2*p)
  · exact ht (Or.inr rfl)
  have hd : u.natAbs^2=3*v.natAbs^2 := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_pow,Int.natAbs_sq,Int.natAbs_sq]
    linarith
  have h1 := Int.natAbs_eq_zero.mp (third_height_obstruction hd)
  rw [h1] at hm
  exact False.elim (h0 (Prod.ext (by nlinarith : u=0) h1))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
