module

public import Goldbach.Research.PairedContinuation.MarkedFacesRowLocal10BAndFirstWaveBracketBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WideLegendreStripCutAndWaveHandoffBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.MarkedFacesRowLocal10BAndFirstWaveBracketBridge
open scoped BigOperators
@[expose] public section

/-- Correlated quadratic strip identity over signed coordinates. -/
theorem quadratic_strip (b c q u : ℤ) :
    (b*q+c*u)^2 = 4*b*c*(q*u)+(b*q-c*u)^2 := by ring

theorem quadratic_strip_clip (b c q u L U : ℤ) (hbc : 0 < b*c) :
    (L ≤ q*u ∧ q*u ≤ U) ↔
      ((b*q+c*u)^2 - 4*b*c*U ≤ (b*q-c*u)^2 ∧
        (b*q-c*u)^2 ≤ (b*q+c*u)^2 - 4*b*c*L) := by
  rw [quadratic_strip]
  constructor
  · rintro ⟨hL, hU⟩
    constructor <;> nlinarith [mul_nonneg hbc.le (sub_nonneg.mpr hL),
      mul_nonneg hbc.le (sub_nonneg.mpr hU)]
  · rintro ⟨hU, hL⟩
    constructor
    · by_contra hn
      have hlt : q*u < L := lt_of_not_ge hn
      nlinarith [mul_pos hbc (sub_pos.mpr hlt)]
    · by_contra hn
      have hlt : U < q*u := lt_of_not_ge hn
      nlinarith [mul_pos hbc (sub_pos.mpr hlt)]

/-- Residual cut applies only after resolved physical composite debit is separated. -/
theorem peel_residual_cut (R resolved residual left middle right : ℕ)
    (cap : residual ≤ left + middle + right)
    (strict : resolved + left + middle + right < R) :
    resolved + residual < R := by linarith

theorem resolved_residual_union_bound (C₁ C₂ : Finset ℕ) (a b : ℕ)
    (h₁ : C₁.card ≤ a) (h₂ : C₂.card ≤ b) :
    (C₁ ∪ C₂).card ≤ a+b :=
  le_trans (Finset.card_union_le C₁ C₂) (Nat.add_le_add h₁ h₂)

/-- Multiplicity accounting for a carrier with positive incident counts. -/
theorem source_multiplicity_balance (S : Finset ℕ) (m : ℕ → ℕ)
    (h : ∀ x ∈ S, 1 ≤ m x) :
    (∑ x ∈ S, m x) = S.card + ∑ x ∈ S, (m x-1) := by
  calc
    _ = ∑ x ∈ S, (1 + (m x-1)) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hp := Nat.sub_add_cancel (h x hx)
      linarith
    _ = _ := by rw [Finset.sum_add_distrib]; simp

theorem k23_cycle_rank_control : (6:ℕ)+1 = 5+2 ∧ 6 < 4*2 := by norm_num

theorem parallel_cycle_control : (2:ℕ)+1 = 2+1 ∧ 2 < 4*1 := by norm_num

/-- A certified edge-disjoint cycle basis of length at least four gives this
    receiver. The sum bound must be produced from actual disjoint edge sets. -/
theorem guarded_cycle_rank_bound (e : ℕ) (cycles : Finset ℕ) (len : ℕ → ℕ)
    (girth : ∀ c ∈ cycles, 4 ≤ len c)
    (edgeBudget : (∑ c ∈ cycles, len c) ≤ e) : 4*cycles.card ≤ e := by
  calc
    4*cycles.card = ∑ c ∈ cycles, (4:ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ c ∈ cycles, len c := Finset.sum_le_sum girth
    _ ≤ e := edgeBudget

/-- The internal coset gap can exceed the seam gap. -/
theorem wheel_six_seam_control : (5:ℕ)-1 > 2*(6-5) := by norm_num

/-- Disjoint-subset deficit: additive receiver after physical debit bounds. -/
theorem disjoint_subset_deficiency (supply debit live deficit : ℕ)
    (balance : debit+live = supply) (h : debit+deficit ≤ supply) : deficit ≤ live := by
  linarith

/-- Once a live frame is placed inside a shell, prime existence is immediate. -/
theorem wave_to_wave_handoff_legendre (A δ j L N : ℕ)
    (persist : ∀ i, 1 ≤ i → i < L → ∃ x, x.Prime ∧ i*A+δ ≤ x ∧ x < (i+1)*A+δ)
    (hj : 1 ≤ j) (hL : j < L)
    (hstart : N^2+1 ≤ j*A+δ) (hend : (j+1)*A+δ ≤ (N+1)^2) :
    ∃ x, x.Prime ∧ N^2 < x ∧ x < (N+1)^2 := by
  obtain ⟨x,hp,hx,hy⟩ := persist j hj hL
  exact ⟨x,hp,by linarith,lt_of_lt_of_le hy hend⟩

/-- Exact two half-open pronic frame endpoints. -/
theorem pronic_frame_endpoints (N : ℕ) :
    N*N+1+N = N*(N+1)+1 ∧ N*(N+1)+1+N = (N+1)^2 := by
  constructor <;> ring

theorem unit_shifted_frame_legendre (N : ℕ)
    (h : ∃ x, x.Prime ∧ N*N+1 ≤ x ∧ x < N*(N+1)+1) :
    ∃ x, x.Prime ∧ N^2 < x ∧ x < (N+1)^2 := by
  obtain ⟨x,hp,hl,hu⟩ := h
  exact ⟨x,hp,by nlinarith,by nlinarith⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WideLegendreStripCutAndWaveHandoffBridge
