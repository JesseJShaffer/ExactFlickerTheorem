import AnalyticGridMass
import AnalyticArcSampling
import AnalyticSlotArc
import AnalyticRulerPhase
import AnalyticCrestSample
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

noncomputable def arcTone (S : Finset ℕ) (w : ℕ → ℝ) (b u : ℝ) :=
  ∑ p ∈ S, (w p:ℂ) * wavePhase (-(b*(u/p)))

noncomputable def arcRead (S : Finset ℕ) (w : ℕ → ℝ) (u : ℝ) :=
  ∑ p ∈ S, w p * slotArc (u/p)

noncomputable def arcGrid (S : Finset ℕ) (w : ℕ → ℝ) (m : ℕ) (u : ℝ) :=
  ∑ p ∈ S, w p * arcSample m (u/p)

theorem arc_grid_tones (S : Finset ℕ) (w : ℕ → ℝ) (m : ℕ) (x y : ℝ) :
    ((arcGrid S w m x - arcGrid S w m y : ℝ):ℂ) =
    ∑ j ∈ range m, ∑ h ∈ range m, ∑ k ∈ range m,
      (slotArc (j/(m:ℝ)):ℂ) * wavePhase (j*(((h:ℝ)-k)/m)) *
      (arcTone S w (h-k:ℝ) x - arcTone S w (h-k:ℝ) y) := by
  rw [arcGrid,arcGrid,←sum_sub_distrib,Complex.ofReal_sum]
  simp only [arcTone,←sum_sub_distrib,mul_sum]
  simp_rw [sum_comm (s:=range m) (t:=S)]
  refine sum_congr rfl fun p _ => ?_
  simp only [arcSample,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_sum,
    grid_weight_expansion,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun h _ => sum_congr rfl fun k _ => ?_
  ring

theorem arc_grid_saving {m B : ℕ} {w : ℕ → ℝ} {S : Finset ℕ} {x y C : ℝ}
    (ht : ∀ h ∈ range m, ∀ k ∈ range m, (B:ℝ)*m *
      ‖arcTone S w (h-k:ℝ) x - arcTone S w (h-k:ℝ) y‖ ≤ C) :
    (B:ℝ)*m * |arcGrid S w m x-arcGrid S w m y| ≤ (m:ℝ)^3*C := by
  rw [←Real.norm_eq_abs,←Complex.norm_real,arc_grid_tones]
  refine three_grid_norm m _ (by positivity) fun j _ h hh k hk => ?_
  rw [norm_mul,norm_mul,phase_one,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (slot_arc_range _).1]
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) (slot_arc_range _).2)
    (by positivity)) (ht h hh k hk)

theorem arc_grid_charge (m B : ℕ) (hm : B^3 ≤ m) (S : Finset ℕ) (w : ℕ → ℝ) (x : ℝ) :
    (B:ℝ)*|arcGrid S w m x - (m:ℝ)^2*arcRead S w x| ≤
      (2*(m:ℝ)^2)*∑ p ∈ S, |w p| := by
  rw [arcGrid,arcRead,mul_sum,←sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (Nat.cast_nonneg _)).trans
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [mul_left_comm ((m:ℝ)^2),←mul_sub,abs_mul,mul_comm |w p|,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (arc_sample_bound m B hm _) (abs_nonneg _)

theorem arc_price_bound {m B : ℕ} (hm : B^3 ≤ m) (hp : 0 < m)
    {w : ℕ → ℝ} {S : Finset ℕ} {x y C : ℝ}
    (ht : ∀ h ∈ range m, ∀ k ∈ range m, (B:ℝ)*m *
      ‖arcTone S w (h-k:ℝ) x - arcTone S w (h-k:ℝ) y‖ ≤ C) :
    (B:ℝ) * |arcRead S w x-arcRead S w y| ≤ C + 4*∑ p ∈ S, |w p| := by
  have h1 := arc_grid_saving ht
  have hg : (B:ℝ)*|arcGrid S w m x-arcGrid S w m y| ≤ (m:ℝ)^2*C := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<m by exact_mod_cast hp)
    linarith only [h1]
  have hh (z : ℝ) := arc_grid_charge m B hm S w z
  have hb : |(B:ℝ)| = B := abs_of_nonneg (Nat.cast_nonneg _)
  have hx := hh x
  have hy := hh y
  rw [←hb,←abs_mul,abs_le] at hx hy hg ⊢
  constructor <;> apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ)^2 by positivity) <;>
    linarith only [hx,hy,hg]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
