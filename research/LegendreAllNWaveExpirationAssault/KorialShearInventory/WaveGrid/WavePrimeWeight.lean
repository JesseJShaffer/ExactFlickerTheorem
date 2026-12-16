import WaveTerminalPacking
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag
open ArithmeticFunction ArithmeticFunction.Moebius
variable {n c p u : ℕ}

/-- The two retained divisors u and pu already pay the full positive weight
    on pu when pu has no larger supported multiple. -/
theorem wave_prime_weight (hc : 1 ≤ c) (hp : p.Prime) (hu : u.Prime)
    (h : p*u ∈ waveTerminal n c) :
    let D := cap2SetSelbergSupport n c
    0 ≤ best D idQ (p*u) ∧ best D idQ (p*u) ≤ -best D idQ u := by
  intro D
  have hs := cap2Set_quadSupport n c hc
  have hpu : p*u ∈ D := (mem_filter.mp h).1
  have hi := hs.closed (dvd_mul_left u p) hpu
  have hcp := Nat.coprime_of_squarefree_mul (hs.free _ hpu)
  have hg := totalG_pos hs
  have hm : moebius (p*u) = 1 := by
    rw [isMultiplicative_moebius.map_mul_of_coprime hcp,moebius_apply_prime hp,
      moebius_apply_prime hu]
    norm_num
  have hne : u ≠ p*u := (lt_mul_of_one_lt_left hu.pos hp.one_lt).ne
  have hlow : 1/kernelG idQ u + 1/kernelG idQ (p*u) ≤
      ∑ m ∈ D.filter (u ∣ ·), 1/kernelG idQ m := by
    have hsub : ({u,p*u} : Finset ℕ) ⊆ D.filter (u ∣ ·) := by
      intro a ha
      rcases mem_insert.mp ha with h'|h'
      · exact h'.symm ▸ mem_filter.mpr ⟨hi,dvd_refl u⟩
      · rw [mem_singleton.mp h']
        exact mem_filter.mpr ⟨hpu,dvd_mul_left _ _⟩
    have h1 := sum_le_sum_of_subset_of_nonneg (f := fun m => 1/kernelG idQ m)
      hsub (fun i h' _ => (one_div_pos.mpr (hs.good i (mem_filter.mp h').1)).le)
    simpa [hne] using h1
  have hq : 1/kernelG idQ u + 1/kernelG idQ (p*u) = (p:ℚ) * (1/kernelG idQ (p*u)) := by
    rw [kernelG_id_eq_totient,kernelG_id_eq_totient,Nat.totient_mul hcp,Nat.totient_prime hp,
      Nat.cast_mul,Nat.cast_sub hp.one_le,Nat.cast_one]
    have h1 : 0 < (p:ℚ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
    have h2 := (Nat.cast_pos (α := ℚ)).mpr (Nat.totient_pos.mpr hu.pos)
    field_simp
    ring
  have hd : D.filter (p*u ∣ ·) = {p*u} := wave_terminal_single h
  have hcast (v : ℕ) : idQ v = (v:ℚ) := by simp [idQ,natCoe_apply,id_apply]
  rw [best,best,hm,moebius_apply_prime hu,hd,sum_singleton,hcast,hcast]
  push_cast
  have ht : 0 < 1/kernelG idQ (p*u) := one_div_pos.mpr (hs.good _ hpu)
  constructor
  · positivity
  · rw [hq] at hlow
    have h3 : 0 ≤ (u:ℚ)/totalG D idQ := div_nonneg (Nat.cast_nonneg _) hg.le
    convert mul_le_mul_of_nonneg_left hlow h3 using 1 <;> ring


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
