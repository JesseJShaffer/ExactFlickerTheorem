import Goldbach.Research.SemiprimeDifference
import Goldbach.Research.CubicRSC.OperationalBlockSums
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.SemiprimeDifference
variable {p d q y R : ℕ}

/-- Inspect the first R+1 integer radii. The strict test protects the 1 × d frame. -/
def radiusPass (R d : ℕ) : Prop :=
  ∀ i ∈ Icc 0 R, 2*i+1 < d → (d+i^2).sqrt ^ 2 ≠ d+i^2

instance instRadiusPass (R d : ℕ) : Decidable (radiusPass R d) := by
  unfold radiusPass
  infer_instance

def waveGate (y R d : ℕ) : Prop := isZRough y d ∧ radiusPass R d

instance instWaveGate (y R d : ℕ) : Decidable (waveGate y R d) := by
  unfold waveGate
  infer_instance

theorem prime_passes_radii (hp : d.Prime) : radiusPass R d := by
  intro i _ hi he
  let M := (d+i^2).sqrt
  have hm : i+1 < M := by
    by_contra! h
    change M^2 = d+i^2 at he
    nlinarith only [hi,he,Nat.pow_le_pow_left h 2]
  have him : i ≤ M := (Nat.le_succ i).trans hm.le
  have hd := Nat.add_right_cancel ((fixed_target_rectangle_area him).trans he)
  have hl : 1 < M-i := Nat.lt_sub_of_add_lt (by rwa [add_comm])
  have hr : 1 < M+i := by linarith
  exact Nat.not_prime_mul hl.ne' hr.ne' (hd.symm ▸ hp)

theorem waveGate_prime (hp : d.Prime) (hy : y < d) : waveGate y R d := by
  refine ⟨above_bank_iff.mpr (fun p pp h => ?_),prime_passes_radii hp⟩
  rwa [(Nat.prime_dvd_prime_iff_eq pp hp).mp h]

theorem waveGate_prime_gap (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p)
    (hpq : p ≤ q) (hg : radiusPass R (p*q)) : p+2*R < q := by
  obtain ⟨_,hl,hr⟩ := odd_mul_eq_trapezoidSum (hp.odd_of_ne_two hp2.ne')
    (hq.odd_of_ne_two (hp2.trans_le hpq).ne') hpq
  let M := (q+p)/2
  let i := (q-p)/2
  change M-i = p at hl
  change M+i = q at hr
  have hi : i ≤ M := le_of_not_gt fun h => by
    rw [Nat.sub_eq_zero_of_le h.le] at hl
    exact hp.ne_zero hl.symm
  have hm : p+i=M := hl ▸ Nat.sub_add_cancel hi
  have he : p*q+i^2 = M^2 := by
    simpa only [hl,hr] using fixed_target_rectangle_area hi
  by_contra! h
  apply hg i (mem_Icc.mpr ⟨Nat.zero_le _, by linarith⟩)
    (by nlinarith only [hr,hm,hp2,hpq,Nat.mul_le_mul_right q hp2.le])
  rw [he,pow_two M,Nat.sqrt_eq,pow_two]

theorem waveGate_composite (hd : 1 < d) (hn : ¬ d.Prime) (hy : 2 ≤ y)
    (hc : d < (y+1)^3) (hg : waveGate y R d) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ y < p ∧ p+2*R < q ∧ p*q = d := by
  have hmin := above_head hd hg.1
  have hle := Nat.minFac_le_div (show 0 < d by linarith) hn
  have he := Nat.mul_div_cancel' (Nat.minFac_dvd d)
  have hh := factor_forced (by linarith : 1 < d.minFac)
    (by linarith : 1 < d/d.minFac) (he.symm ▸ hc : d.minFac*(d/d.minFac) < (y+1)^3)
    (by rw [he]; exact hg.1)
  exact ⟨_,_,hh.1,hh.2,hmin,waveGate_prime_gap hh.1 hh.2 (hy.trans_lt hmin) hle
    (by rw [he]; exact hg.2),he⟩

theorem waveGate_wall (hd : 1 < d) (hn : ¬ d.Prime) (hy : 2 ≤ y)
    (hc : d < (y+1)^3) (hg : waveGate y R d) : (y+1)*(y+1+2*R) < d := by
  obtain ⟨p,q,_,_,hp,hq,rfl⟩ := waveGate_composite hd hn hy hc hg
  exact lt_of_le_of_lt (Nat.mul_le_mul hp (Nat.add_le_add_right hp _))
    (Nat.mul_lt_mul_of_pos_left hq (by linarith))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
