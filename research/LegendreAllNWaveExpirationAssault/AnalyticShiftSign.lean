import AnalyticHeldPayment
import AnalyticHeldRate
import RankRulerSchedule
import RemoteColumns
import OwnerPairs
import PureOwnerFold
import EarlierLabelCells
import Topologies.Domains.ExactExponentDomains_PrimeEx
import Mathlib.Analysis.Complex.ExponentialBounds
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open Topologies.Domains.ExactExponentDomains_PrimeEx

theorem exterior_price_limit {N : ℕ} {v : ℕ × ℕ} (hl : 568000 ≤ Nat.log 2 N)
    (hv : v ∈ ownerPairs N) : Real.log v.1 ≤ 1600000*(bankExponent N:ℝ) := by
  obtain ⟨_,hp,hj,_,_,ht⟩ := paid_pair_spec hv
  have hn : 2 ≤ N := by linarith only [hl,Nat.log_le_self 2 N]
  have hh : v.1 ≤ N*N := by
    unfold pairAddress at ht
    linarith only [ht,Nat.mul_le_mul_right N hn,Nat.mul_le_mul_left v.1 hj]
  have ht' : (v.1:ℝ) ≤ ((2:ℝ)^(Nat.log 2 N+1))^2 := by
    exact_mod_cast (show v.1 ≤ (2^(Nat.log 2 N+1))^2 by
      rw [sq]
      have h := Nat.lt_pow_succ_log_self (by norm_num : 1<2) N
      exact hh.trans (Nat.mul_le_mul h.le h.le))
  have he := Real.log_le_log (Nat.cast_pos.mpr hp.pos) ht'
  rw [Real.log_pow,Real.log_pow,Nat.cast_ofNat] at he
  have hb : ((Nat.log 2 N+1:ℕ):ℝ) ≤ 1136000*bankExponent N := by exact_mod_cast (bank_scale hl).2
  have h2 : Real.log 2 ≤ 7/10 := by linarith only [Real.log_two_lt_d9]
  linarith only [he,hb,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 N+1)),
    Nat.cast_nonneg (α:=ℝ) (bankExponent N)]

noncomputable def signedHold (N z D : ℕ) (v : ℕ × ℕ) :=
  (heldTime N v.1 v.2:ℝ) * (Real.log v.1 - shiftReturn N z D v)

theorem shift_high_nonpos {N D : ℕ} {v : ℕ × ℕ} (hl : 568000 ≤ Nat.log 2 N)
    (hv : v ∈ remoteOwners N (rankRuler N) D)
    (hr : 24 ≤ bigOmega (pairAddress v)) : signedHold N (rankRuler N) D v ≤ 0 := by
  have he := (mem_filter.mp hv).1
  have hh := (Nat.pow_le_pow_right (by norm_num : 0 < 2) hr).trans
    (pure_short_faces he).symm.le
  have ht : (shortFaces v).card ≤ ((shortFaces v).erase 1).card+1 := by
    by_cases h : 1 ∈ shortFaces v
    · exact (card_erase_add_one h).symm.le
    rw [erase_eq_of_notMem h]
    exact Nat.le_succ _
  have hu : (4000000:ℝ) ≤ ((shortFaces v).erase 1).card :=
    by exact_mod_cast (show 4000000 ≤ ((shortFaces v).erase 1).card by linarith only [hh,ht])
  rcases Nat.eq_zero_or_pos (heldTime N v.1 v.2) with hz|hz
  · simp [signedHold,hz]
  apply mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
  have hp := exterior_price_limit hl (mem_filter.mp (mem_sdiff.mp he).1).1
  linarith only [whole_shift_rate hl hv hz,hp,
    mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) (bankExponent N))]
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
