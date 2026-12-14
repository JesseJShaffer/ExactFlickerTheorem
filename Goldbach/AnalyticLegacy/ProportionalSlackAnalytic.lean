import Goldbach.Research.MirroredMUR.BitmapRemainder
import Goldbach.Research.MirroredMUR.ShellIndexSlack
import Mathlib.NumberTheory.LSeries.WeakPNT

/-! Weak-PNT asymptotic bounds for `ProportionalSlack` and `ShellIndexSlack`
(quarantined in `GoldbachAnalyticLegacy`). -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.AnalyticLegacy.ProportionalSlackAnalytic

open Filter Topology
open Goldbach.Research.MirroredMUR
open PrimePulseGenerator.FactorialPrimorialGeneratorSource (IsNextPrimeAboveCutoff)

private theorem floorPrime_atTop : Tendsto floorPrime atTop atTop := by
  apply tendsto_atTop.mpr
  intro N
  obtain ⟨p,big,prime⟩ := Nat.exists_infinite_primes N
  filter_upwards [eventually_ge_atTop (max 3 p)] with n hn
  exact big.trans ((floorPrime_spec ((le_max_left 3 p).trans hn)).2.2.2 _ prime
    ((le_max_right 3 p).trans hn))

private theorem theta_floorPrime {n : ℕ} (hn : 3≤n) :
    Chebyshev.theta (floorPrime n)=Chebyshev.theta n := by
  have spec := floorPrime_spec hn
  have eq : Nat.primesLE (floorPrime n)=Nat.primesLE n := by
    ext p
    simp only [Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.trans spec.2.2.1,h.2⟩,fun h => ⟨spec.2.2.2 _ h.2 h.1,h.2⟩⟩
  simp only [Chebyshev.theta_eq_sum_primesLE_log,eq]

/-- Relative distance to the greatest prime at or below n tends to zero. -/
theorem relative_predecessor_gap :
    Tendsto (fun n : ℕ => ((n-floorPrime n : ℕ) : ℝ)/n) atTop (𝓝 0) := by
  have thetaNat : Tendsto (fun n : ℕ => Chebyshev.theta n/(n : ℝ)) atTop (𝓝 1) :=
    Chebyshev.tendsto_theta_div_atTop.comp tendsto_natCast_atTop_atTop
  have ratio := thetaNat.div (thetaNat.comp floorPrime_atTop) (by norm_num : (1 : ℝ)≠0)
  have near : Tendsto (fun n : ℕ => (floorPrime n : ℝ)/n) atTop (𝓝 1) := by
    have hh := ratio.congr' (f₂ := fun n : ℕ => (floorPrime n : ℝ)/n) (by
      filter_upwards [eventually_ge_atTop 3,thetaNat.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))]
        with n hn pos
      change 0<Chebyshev.theta n/(n : ℝ) at pos
      have thetaNe : Chebyshev.theta n≠0 := by intro h; simp [h] at pos
      have pn : (floorPrime n : ℝ)≠0 := by exact_mod_cast (floorPrime_spec hn).1.pos.ne'
      change (Chebyshev.theta n/n)/(Chebyshev.theta (floorPrime n)/(floorPrime n : ℝ)) = _
      rw [theta_floorPrime hn]
      field_simp)
    simpa using hh
  have diff := (tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ))).sub near
  have hh := diff.congr' (f₂ := fun n : ℕ => ((n-floorPrime n : ℕ) : ℝ)/n) (by
    filter_upwards [eventually_ge_atTop 3] with n hn
    have nn : (n : ℝ)≠0 := by exact_mod_cast (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hn).ne'
    rw [Nat.cast_sub (floorPrime_spec hn).2.2.1]
    change 1-(floorPrime n : ℝ)/n=((n : ℝ)-floorPrime n)/n
    field_simp)
  simpa using hh

/-- One threshold works for every subsequent legal bitmap shift on all six
even rails. The positive real proportion is fixed before the target. -/
theorem eventual_bitmap_slack_proportion {ε : ℝ} (positive : 0<ε) :
    ∃ N : ℕ, ∀ P Q s : ℕ, P.Prime → 3≤P → IsNextPrimeAboveCutoff P Q →
      P+3+2*s≤Q+1 → N≤P+3+2*s → (bitmapRemainder P s : ℝ)<ε*(P+3+2*s : ℕ) := by
  obtain ⟨K,small⟩ := eventually_atTop.mp (relative_predecessor_gap.eventually (gt_mem_nhds positive))
  refine ⟨K+3,?_⟩
  intro P Q s hp h3 next stop large
  let n := P+2*s
  have hn : 3≤n := h3.trans (Nat.le_add_right P (2*s))
  have eq : floorPrime n=P := by
    have f := floorPrime_spec hn
    apply le_antisymm _ (f.2.2.2 _ hp (Nat.le_add_right P (2*s)))
    by_contra! past
    have hlt : floorPrime n + 1 < Q + 1 := calc
      floorPrime n + 1 ≤ n + 1 := Nat.add_le_add_right f.2.2.1 1
      _ < n + 3 := Nat.add_lt_add_left (Nat.lt_succ_of_lt (Nat.lt_succ_self 1) : (1 : ℕ) < 3) n
      _ = P + 3 + 2 * s := Nat.add_right_comm P (2 * s) 3
      _ ≤ Q + 1 := stop
    exact next.2.2 _ past (Nat.lt_of_succ_lt_succ hlt) f.1
  have hKn3 : K + 3 ≤ n + 3 := by
    change K + 3 ≤ P + 2 * s + 3
    rw [Nat.add_right_comm P (2 * s) 3]
    exact large
  have gap := small n (Nat.le_of_add_le_add_right hKn3)
  change ((n-floorPrime n : ℕ) : ℝ)/n<ε at gap
  have pos : (0 : ℝ)<n := by exact_mod_cast Nat.lt_of_lt_of_le (Nat.succ_pos 2) hn
  have room := (div_lt_iff₀ pos).mp gap
  have bound : bitmapRemainder P s≤n-floorPrime n := by
    rw [eq]
    unfold bitmapRemainder n
    rw [Nat.add_sub_cancel_left P (2 * s)]
    exact Nat.mul_le_mul_left 2 (Nat.sub_le s _)
  have scale : (n : ℝ)≤((P+3+2*s : ℕ) : ℝ) := by
    exact_mod_cast (Nat.add_le_add_right (Nat.le_add_right P 3) (2*s) : n≤P+3+2*s)
  exact lt_of_le_of_lt (by exact_mod_cast bound) (room.trans_le (mul_le_mul_of_nonneg_left scale positive.le))

/-- For a fixed number of physical wave copies m, any positive proportion
of the chosen wavelength also eventually bounds the integer slack. -/
theorem eventual_bitmap_slack_per_wave {ε : ℝ} (positive : 0<ε) {m : ℕ} (hm : 0<m) :
    ∃ N : ℕ, ∀ P Q s W : ℕ, P.Prime → 3≤P → IsNextPrimeAboveCutoff P Q →
      P+3+2*s≤Q+1 → N≤P+3+2*s → P+3+2*s≤m*W → (bitmapRemainder P s : ℝ)<ε*W := by
  have pos : (0 : ℝ)<m := by exact_mod_cast hm
  obtain ⟨N,small⟩ := eventual_bitmap_slack_proportion (div_pos positive pos)
  refine ⟨N,?_⟩
  intro P Q s W hp h3 next stop big span
  have realSpan : ((P+3+2*s : ℕ) : ℝ)≤(m : ℝ)*W := by exact_mod_cast span
  calc
    (bitmapRemainder P s : ℝ) < ε/m*((P+3+2*s : ℕ) : ℝ) := small P Q s hp h3 next stop big
    _ ≤ ε/m*((m : ℝ)*W) := mul_le_mul_of_nonneg_left realSpan (div_pos positive pos).le
    _ = ε*W := by field_simp

/-- Each prescribed positive fraction of the shell index eventually
bounds the integer displacement, unconditionally by the native weak PNT. -/
theorem eventual_shell_slack_proportion {ε : ℝ} (positive : 0 < ε) :
    ∃ N : ℕ, ∀ S ≥ N, (backwardShellSlack S : ℝ) < ε*S := by
  obtain ⟨N, small⟩ := eventually_atTop.mp
    (relative_predecessor_gap.eventually (gt_mem_nhds positive))
  refine ⟨max N 1, ?_⟩
  intro S big
  have pos : 1 ≤ S := (le_max_right _ _).trans big
  have growth : S ≤ shellTop S :=
    Nat.le_mul_of_pos_right S (Nat.lt_of_lt_of_le (Nat.succ_pos 1) (Nat.le_add_left 2 S))
  have sample := small (shellTop S) ((le_max_left _ _).trans (big.trans growth))
  change ((shellTop S-floorPrime (shellTop S) : ℕ) : ℝ) / (shellTop S : ℝ) < ε at sample
  have realTop : (0 : ℝ) < shellTop S := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (pos.trans growth)
  have cap := (div_lt_iff₀ realTop).mp sample
  have cost : backwardShellSlack S * (S+2) ≤ shellTop S - floorPrime (shellTop S) :=
    (Nat.mul_le_mul_left (backwardShellSlack S)
      (Nat.add_le_add_right (Nat.le_add_right S (floorPrime (shellTop S)).sqrt) 2)).trans
      (shell_slack_cost pos)
  have factor : (0 : ℝ) < (S : ℝ)+2 := by positivity
  apply (mul_lt_mul_iff_of_pos_right factor).mp
  calc
    (backwardShellSlack S : ℝ) * ((S : ℝ)+2) ≤ ((shellTop S-floorPrime (shellTop S) : ℕ) : ℝ) := by
      exact_mod_cast cost
    _ < ε * (shellTop S : ℝ) := cap
    _ = (ε*S) * ((S : ℝ)+2) := by simp [shellTop, mul_assoc]

end ExactFlickerTheorem.Goldbach.AnalyticLegacy.ProportionalSlackAnalytic
