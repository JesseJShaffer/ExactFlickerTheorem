module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic

set_option autoImplicit false

namespace ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.TargetedWaveSegmentGeometry

@[expose] public section

theorem exists_complete_aligned_wave_in_shell (N W : ℕ) (pos : 1 ≤ W) (bound : W ≤ N) :
    ∃ k, N^2 < k*W ∧ (k+1)*W ≤ (N+1)^2 := by
  let t := N^2 / W
  have hdiv : t*W + N^2%W = N^2 := by
    simpa [t, Nat.mul_comm] using Nat.div_add_mod (N^2) W
  have rem : N^2%W < W := Nat.mod_lt _ pos
  refine ⟨t+1, ?_, ?_⟩
  · calc
      N^2 = t*W + N^2%W := hdiv.symm
      _ < t*W + W := Nat.add_lt_add_left rem _
      _ = (t+1)*W := by rw [Nat.add_mul, Nat.one_mul]
  · have hfloor : t*W ≤ N^2 := Nat.div_mul_le_self _ _
    calc
      (t+1+1)*W = t*W + W + W := by simp only [Nat.add_mul, Nat.one_mul]
      _ ≤ N^2 + N + N := Nat.add_le_add (Nat.add_le_add hfloor bound) bound
      _ ≤ N^2 + N + N + 1 := Nat.le_succ _
      _ = (N+1)^2 := by
        simp only [pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.add_assoc]

private theorem no_ordered_second_hit {a L q x y : ℕ}
    (ax : a ≤ x) (yt : y < a+L) (large : L < q) (qx : q ∣ x) (qy : q ∣ y)
    (xy : x ≤ y) : x=y := by
  by_contra h
  have gap : 0 < y-x := Nat.sub_pos_of_lt (lt_of_le_of_ne xy h)
  have lower : q ≤ y-x := Nat.le_of_dvd gap (Nat.dvd_sub qy qx)
  have width : x+(y-x)=y := by rw [Nat.add_comm, Nat.sub_add_cancel xy]
  have lower' := Nat.add_le_add_left lower x
  have upper : y < x+q := lt_of_lt_of_le yt (Nat.add_le_add ax (Nat.le_of_lt large))
  rw [width] at lower'
  exact (Nat.not_le_of_gt upper) lower'

theorem single_hit_tail_at_most_one (a L q x y : ℕ)
    (ax : a ≤ x) (xt : x < a+L) (ay : a ≤ y) (yt : y < a+L)
    (large : L < q) (qx : q ∣ x) (qy : q ∣ y) : x=y := by
  rcases le_total x y with h|h
  · exact no_ordered_second_hit ax yt large qx qy h
  · exact (no_ordered_second_hit ay xt large qy qx h).symm

theorem anchor_halo_coprime_immunity (C t p : ℕ) (hp : p.Prime) (hC : p ∣ C)
    (cop : Nat.Coprime t C) : ¬ p ∣ C+t ∧ (t ≤ C → ¬ p ∣ C-t) := by
  have no : ¬ p ∣ t := by
    intro hd
    have both := Nat.dvd_gcd hd hC
    exact hp.not_dvd_one (cop ▸ both)
  constructor
  · intro hit
    exact no (by simpa using Nat.dvd_sub hit hC)
  · intro le hit
    apply no
    have h : C-(C-t)=t := Nat.sub_sub_self le
    rw [← h]
    exact Nat.dvd_sub hC hit

theorem wave_segment_multi_survivor_pigeonhole (U C_hit : Finset ℕ) (D m : ℕ)
    (supply : D+m ≤ U.card) (debit : C_hit.card ≤ D) :
    m ≤ (U \ C_hit).card := by
  have coverage : U.card ≤ (U \ C_hit).card + C_hit.card :=
    Finset.card_le_card_sdiff_add_card
  exact Nat.le_of_add_le_add_right (calc
    m+D = D+m := Nat.add_comm _ _
    _ ≤ U.card := supply
    _ ≤ (U \ C_hit).card + C_hit.card := coverage
    _ ≤ (U \ C_hit).card + D := Nat.add_le_add_left debit _)

end

end ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.TargetedWaveSegmentGeometry
