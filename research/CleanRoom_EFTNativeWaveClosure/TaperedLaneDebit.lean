module

public import TaperedLaneSupply

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore

/-- Use the h-sized prefix for weights, retaining the complete N-sized
square frontier for first ownership. -/
def laneDebit (N h B x : ℕ) : ℚ :=
  let S := sharpFrontierSources N x
  if S = ∅ then 0 else
    shadowDivisorWeight (S.erase x.minFac)
      (fun d => taperedLabel h B d - taperedLabel h B (x.minFac*d))

theorem lane_shadow_split {h N x : ℕ} (hn : 1 ≤ N) (hh : h ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) (B : ℕ) :
    taperedShadow h B x = laneDebit N h B x +
      taperedMass h B * (if x.Prime then 1 else 0) := by
  have hs : taperedShadow h B x =
      shadowDivisorWeight (sharpFrontierSources N x) (taperedLabel h B) := by
    have he {r : ℕ} (hr : r ∈ Finset.Icc 1 h) : r ∈ Finset.Icc 1 N :=
      Finset.Icc_subset_Icc le_rfl hh hr
    unfold taperedShadow
    rw [Finset.sum_congr rfl (fun r hr => congrArg (fun u => taperedWeight h B r * u)
      (tapered_ray_exchange (he hr) hl))]
    unfold shadowDivisorWeight taperedLabel
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [hs]
  unfold laneDebit
  by_cases hp : x.Prime
  · have he : sharpFrontierSources N x = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p h
      have hr := Finset.mem_filter.mp h
      have hle := (Finset.mem_Icc.mp hr.1).2
      have he := (hp.eq_one_or_self_of_dvd _ hr.2.2.1).resolve_left hr.2.1.ne_one
      nlinarith
    simp [he,hp,shadowDivisorWeight,tapered_unit_label]
  · have hg := port_composite_source hn hl hu hp
    have hne : sharpFrontierSources N x ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨_,hg⟩
    simp only [ite_eq_right hp,ite_eq_right hne,mul_zero,add_zero]
    exact shadow_divisor_weight_pivot hg _

theorem tapered_lane_address {i j A W h N : ℕ} (hw : 0 < W)
    (hl : N*N ≤ A) (hu : A < N*N+W) (hh : W*h ≤ N)
    (hi : i ∈ Finset.range h) (hj : j ∈ Finset.range h) :
    let x := A+W*(0+i+j+1)
    N*N < x ∧ x < (N+1)*(N+1) ∧ x ∈ waveInterval W (A%W) (A/W+(0+i+j+1)) := by
  intro x
  have hp : 0 < W*(0+i+j+1) := Nat.mul_pos hw (Nat.succ_pos _)
  have hk := Nat.mul_le_mul_left W (show 0+i+j+1+1 ≤ h+h by
    linarith [Finset.mem_range.mp hi,Finset.mem_range.mp hj])
  have he : (A/W+(0+i+j+1))*W+A%W=x := by
    dsimp [x]
    linarith only [Nat.div_add_mod A W]
  refine ⟨hl.trans_lt (Nat.lt_add_of_pos_right hp),?_,Finset.mem_Ico.mpr ⟨he.le,?_⟩⟩
  · dsimp [x]
    linarith only [hk,hu,hh]
  · linarith only [he,hw]

theorem lane_debit_balance {A W h N : ℕ} (hw : 0 < W) (hn : 1 ≤ N)
    (hl : N*N ≤ A) (hu : A < N*N+W) (hh : W*h ≤ N) (B : ℕ) :
    laneTriangle A W h (taperedShadow h B) =
      laneTriangle A W h (laneDebit N h B) +
      taperedMass h B * laneTriangle A W h (fun x => if x.Prime then 1 else 0) := by
  unfold laneTriangle phaseTriangle
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨h1,h2,_⟩ := tapered_lane_address hw hl hu hh hi hj
  exact lane_shadow_split hn ((Nat.le_mul_of_pos_left h hw).trans hh) h1 h2 B

theorem lane_debit_floor {A W h N : ℕ} (hw : 0 < W) (hn : 1 ≤ N)
    (ha : A.Coprime W) (hl : N*N ≤ A) (hu : A < N*N+W) (hh : W*h ≤ N) (B : ℕ) :
    laneFloor W h B - laneTriangle A W h (laneDebit N h B) ≤
      taperedMass h B * laneTriangle A W h (fun x => if x.Prime then 1 else 0) := by
  have he := lane_supply_floor hw ha h B
  rw [lane_debit_balance hw hn hl hu hh B] at he
  linarith only [he]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
