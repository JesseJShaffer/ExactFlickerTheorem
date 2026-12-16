import Goldbach.Research.LegendreDivisorLedger.ReciprocalUpperCredit
import Goldbach.Research.JhObstruction.JhHeadTurnover

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset FirstWave CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock

variable {x y z p u W t h N q : ℕ}

def spillAt (z x : ℕ) :=
  if bankPart z x = 1 then (∅ : Finset ℕ) else upperBand z x

theorem step_cofactor_read (hp : p.Prime) (hl : z < p) (hy : y ≤ z) :
    u ∈ stepBank W t h p y ↔ u ∈ cofactorBand W t h p ∧ isZRough y (p*u) := by
  have hr : isZRough y p := by
    refine above_bank_iff.mpr fun a ha hd => ?_
    rw [(Nat.prime_dvd_prime_iff_eq ha hp).mp hd]
    exact hy.trans_lt hl
  rw [stepBank,mem_filter,bilateral_read,and_iff_right hr]
  refine and_congr_right fun _ => ?_
  exact ⟨fun hf a ha => hf a (mem_filter.mp ha).1 (mem_filter.mp ha).2,
    fun hf a ha h => hf a (mem_filter.mpr ⟨ha,h⟩)⟩

theorem spill_cofactor_read (hw : 0 < W) (ht : 1 ≤ t)
    (hc : (t+h)*W-1 < (z+1)^3) (hy : y ≤ z) (hp : p.Prime) (hl : z < p) :
    u ∈ stepBank W t h p y \ pairBank W t h p ↔
      p+2 ≤ u ∧ p*u ∈ spanW W t h ∧ isZRough y (p*u) ∧ bankPart z (p*u) ≠ 1 := by
  rw [pow_succ,sq] at hc
  rw [mem_sdiff,← step_exact hc hl,step_cofactor_read hp hl hy,
    step_cofactor_read hp hl le_rfl,mem_cofactorBand hw ht hp.pos]
  have hb (hu : p+2 ≤ u) : bankPart z (p*u) = 1 ↔ isZRough z (p*u) :=
    bank_unit_iff (Nat.mul_pos hp.pos (by linarith))
  exact ⟨fun ⟨⟨⟨hu,hs⟩,ha⟩,hn⟩ => ⟨hu,hs,ha,fun hh => hn ⟨⟨hu,hs⟩,(hb hu).mp hh⟩⟩,
    fun ⟨hu,hs,ha,hn⟩ => ⟨⟨⟨hu,hs⟩,ha⟩,fun hh => hn ((hb hu).mpr hh.2)⟩⟩

theorem spill_factor_gap (hx : p*u ∈ shellSet N) (hy : 2 ≤ y)
    (hr : isZRough y (p*u)) (hn : p ≤ N) : p+2 ≤ u := by
  have hlt := hn.trans_lt ((reciprocal_shell_cut hx).mp hn)
  have ho : Odd (p*u) := Nat.not_even_iff_odd.mp (fun h =>
    (above_bank_iff.mp hr 2 Nat.prime_two (even_iff_two_dvd.mp h)).not_ge hy)
  obtain ⟨a,ha⟩ := ho.of_dvd_nat (dvd_mul_right p u)
  obtain ⟨b,hb⟩ := ho.of_dvd_nat (dvd_mul_left u p)
  have hab : a < b := by linarith
  linarith

theorem spill_fibre_transpose (hw : 0 < W) (ht : 1 ≤ t)
    (hf : spanW W t h ⊆ shellSet N) (hc : (t+h)*W-1 < (z+1)^3)
    (hy : 2 ≤ y) (hz : y ≤ z) (hp : p.Prime) (hl : z < p) :
    (stepBank W t h p y \ pairBank W t h p).card =
      (((spanW W t h).filter (isZRough y)).filter fun x => p ∈ spillAt z x).card := by
  refine card_bij (fun u _ => p*u) ?_ ?_ ?_
  · intro u hu
    obtain ⟨hpu,hs,hr,hb⟩ := (spill_cofactor_read hw ht hc hz hp hl).mp hu
    have hx := hf hs
    have hpn : p ≤ N := le_of_not_gt fun he =>
      (he.trans_le (show p ≤ u by linarith)).not_ge
        ((reciprocal_shell_cut (show u*p ∈ shellSet N by rwa [mul_comm])).mpr he)
    rw [mem_filter,mem_filter,spillAt,ite_eq_right hb,upperBand,mem_filter,proper_read_on_shell hx]
    exact ⟨⟨hs,hr⟩,⟨hp,hpn,dvd_mul_right _ _⟩,hl⟩
  · exact fun _ _ _ _ hh => Nat.eq_of_mul_eq_mul_left hp.pos hh
  · intro x hx
    obtain ⟨hs,ha⟩ := mem_filter.mp hx
    obtain ⟨hs,hr⟩ := mem_filter.mp hs
    have hb : bankPart z x ≠ 1 := fun hh => by simp [spillAt,hh] at ha
    rw [spillAt,ite_eq_right hb,upperBand,mem_filter,proper_read_on_shell (hf hs)] at ha
    obtain ⟨⟨_,hpn,u,rfl⟩,_⟩ := ha
    exact ⟨u,(spill_cofactor_read hw ht hc hz hp hl).mpr
      ⟨spill_factor_gap (hf hs) hy hr hpn,hs,hr,hb⟩,rfl⟩

theorem head_spill_transpose (hw : 0 < W) (ht : 1 ≤ t)
    (hf : spanW W t h ⊆ shellSet N) (hc : (t+h)*W-1 < (z+1)^3)
    (hy : 2 ≤ y) (hz : y ≤ z) (hq : q ≤ z+1) :
    headSpill W t h q z y =
      ∑ x ∈ (spanW W t h).filter (isZRough y), (spillAt z x).card := by
  let P := sourceBank q ((t+h)*W-1)
  let A := (spanW W t h).filter (isZRough y)
  calc
    _ = ∑ p ∈ P, (A.filter fun x => p ∈ spillAt z x).card := by
      refine sum_congr rfl fun p hp => ?_
      split
      · rename_i hle
        symm
        refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx => ?_)
        have ha := (mem_filter.mp hx).2
        unfold spillAt at ha
        split at ha
        · exact notMem_empty _ ha
        · exact (mem_filter.mp ha).2.not_ge hle
      · exact spill_fibre_transpose hw ht hf hc hy hz (mem_filter.mp hp).2
          (lt_of_not_ge (by assumption))
    _ = ∑ x ∈ A, (spillAt z x).card := by
      simp_rw [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun x hx => ?_
      rw [← card_filter]
      apply congrArg card
      ext p
      rw [mem_filter,and_iff_right_iff_imp]
      intro hp
      unfold spillAt at hp
      split at hp
      · exact (notMem_empty _ hp).elim
      obtain ⟨hp,hpz⟩ := mem_filter.mp hp
      have hs := (mem_filter.mp hx).1
      obtain ⟨pp,hpn,_⟩ := (proper_read_on_shell (hf hs)).mp hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.trans hpz,Nat.le_sqrt.mpr
        (((Nat.mul_le_mul hpn hpn).trans (mem_Ioc.mp (hf hs)).1.le).trans
          (Nat.le_sub_one_of_lt (mem_Ico.mp hs).2))⟩,pp⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
