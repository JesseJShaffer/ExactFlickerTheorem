module

public import ExteriorMovingCredit
public import Goldbach.Research.PairedContinuation.SingleSumDiffOfSquaresAndPrimorialBirthBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SingleSumDiffOfSquaresAndPrimorialBirthBridge
@[expose] public section

/-- Split v at an arbitrary prime threshold without losing repeated factors. -/
theorem moving_source_split (Y : ℕ) {v : ℕ} (hv : 0 < v) :
    ∃ a u : ℕ, v = a*u ∧ (∀ p : ℕ, p.Prime → p ∣ a → p ≤ Y) ∧
      (∀ p : ℕ, p.Prime → p ∣ u → Y < p) := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases h : ∀ p : ℕ, p.Prime → p ∣ v → Y < p
    · refine ⟨1,v,by simp,?_,h⟩
      intro p hp hd
      exact (hp.not_dvd_one hd).elim
    push Not at h
    obtain ⟨p,hp,hd,hy⟩ := h
    have h0 : 0 < v/p := Nat.div_pos (Nat.le_of_dvd hv hd) hp.pos
    obtain ⟨a,u,ha,hh,hu⟩ := ih (v/p) (Nat.div_lt_self hv hp.one_lt) h0
    refine ⟨p*a,u,?_,?_,hu⟩
    · rw [mul_assoc,← ha,Nat.mul_div_cancel' hd]
    · intro q hq hqd
      rcases hq.dvd_mul.mp hqd with hx|hx
      · exact (Nat.le_of_dvd hp.pos hx).trans hy
      · exact hh q hq hx

theorem moving_weight_calibration (i v : ℕ) :
    movingWeight i v =
      -(movingCalibration (i+1) (rayBit v) - movingCalibration i (rayBit v)) := by
  simp only [movingWeight,dyadicWeight,movingCalibration,rayFirst,one_mul]
  ring

/-- Every step reads only the prime powers of v up to the shared cut.
The multiplier u can have arbitrary multiplicities above the cut. -/
theorem moving_weight_strip {i Z u : ℕ} (a : ℕ) (hi : i < Z)
    (hu : ∀ p : ℕ, p.Prime → p ∣ u → 16*Z < p) :
    movingWeight i (a*u) = movingWeight i a := by
  rw [moving_weight_calibration,moving_weight_calibration]
  congr 1
  apply moving_jump_local
  intro m h1 h2
  have hm : 0 < m := Nat.zero_lt_of_lt h1
  have hc : m.Coprime u := by
    by_contra h
    obtain ⟨p,hp,hpm,hpu⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hle := Nat.le_of_dvd hm hpm
    have hlt := hu p hp hpu
    linarith
  simp only [rayBit,hc.dvd_mul_right]

theorem moving_active_head {i Z a u : ℕ} (hi : i < Z) (ha : 1 ≤ a)
    (hu : ∀ p : ℕ, p.Prime → p ∣ u → 16*Z < p)
    (hx : movingWeight i (a*u) ≠ 0) : i+1 ≤ a := by
  rw [moving_weight_strip a hi hu] at hx
  change i < a
  apply lt_of_not_ge
  intro h
  apply hx
  rw [movingWeight,dyadic_weight_zero 1 ha (h.trans (Nat.le_succ i)),
      dyadic_weight_zero 1 ha h,sub_zero]

/-- A suffix of active levels telescopes even when the cut depends on the terminal. -/
theorem moving_suffix_strip {t Z u : ℕ} (a : ℕ) (ht : t ≤ Z)
    (hu : ∀ p : ℕ, p.Prime → p ∣ u → 16*Z < p) :
    (∑ i ∈ Finset.Ico t Z, movingWeight i (a*u)) =
      dyadicWeight Z 1 a - dyadicWeight t 1 a := by
  have he : (∑ i ∈ Finset.Ico t Z, movingWeight i (a*u)) =
      ∑ i ∈ Finset.Ico t Z, movingWeight i a :=
    Finset.sum_congr rfl fun _ hi => moving_weight_strip a (Finset.mem_Ico.mp hi).2 hu
  rw [he]
  exact Finset.sum_Ico_sub (fun i => dyadicWeight i 1 a) ht

theorem moving_short_head_score {Z a u : ℕ} (ha : 1 ≤ a) (hz : a ≤ Z)
    (hu : ∀ p : ℕ, p.Prime → p ∣ u → 16*Z < p) :
    (∑ i ∈ Finset.Ico 0 Z, movingWeight i (a*u)) = if a = 1 then -1 else 0 := by
  rw [moving_suffix_strip a (Nat.zero_le Z) hu,dyadic_weight_zero 1 ha hz,
    moving_initial_weight]
  split <;> simp

theorem moving_short_head_vanishes {t Z a u : ℕ} (ha : 1 ≤ a) (hat : a ≤ t) (ht : t ≤ Z)
    (hu : ∀ p : ℕ, p.Prime → p ∣ u → 16*Z < p) :
    (∑ i ∈ Finset.Ico t Z, movingWeight i (a*u)) = 0 := by
  rw [moving_suffix_strip a ht hu,dyadic_weight_zero 1 ha (hat.trans ht),
    dyadic_weight_zero 1 ha hat,sub_zero]

/-- The remaining product cannot reach its sixth birth threshold.
The exponent comparison uses the full open square shell. -/
theorem moving_sixth_horizon {N Z u : ℕ} (hn : 1 ≤ N) (hz : 1 ≤ Z)
    (ht : N^3 < (Z+1)^20)
    (hp : N^159*u^140 < (N*N+2*N)^140) :
    u < (16*Z+1)^6 := by
  have h1 : u^140 < 3^140*N^121 := by
    apply Nat.lt_of_mul_lt_mul_left (a := N^159)
    refine hp.trans_le ?_
    calc
      _ ≤ (3*N*N)^140 := Nat.pow_le_pow_left (by nlinarith) _
      _ = _ := by ring
  have h2 : N^121 ≤ (Z+1)^840 := calc
    _ ≤ N^126 := Nat.pow_le_pow_right hn (by norm_num)
    _ = (N^3)^42 := by rw [← pow_mul]
    _ ≤ ((Z+1)^20)^42 := Nat.pow_le_pow_left ht.le _
    _ = _ := by rw [← pow_mul]
  have h3 : 3*(Z+1)^6 ≤ (16*Z+1)^6 := calc
    _ ≤ 2^6*(Z+1)^6 := Nat.mul_le_mul_right _ (by norm_num)
    _ = (2*(Z+1))^6 := by rw [mul_pow]
    _ ≤ _ := Nat.pow_le_pow_left (by linarith) _
  apply (Nat.pow_lt_pow_iff_left (n := 140) (by norm_num)).mp
  refine h1.trans_le ((Nat.mul_le_mul_left _ h2).trans ?_)
  rw [show (3:ℕ)^140*(Z+1)^840 = (3*(Z+1)^6)^140 by rw [mul_pow,← pow_mul]]
  exact Nat.pow_le_pow_left h3 _

/-- Any nonzero signed level has at most five remaining prime factors.
This statement holds before testing primality of the terminal b. -/
theorem moving_five_remaining {N Z i v a u b R : ℕ}
    (hn : 1 ≤ N) (hi : i < Z) (ht : N^3 < (Z+1)^20)
    (hv : 0 < v) (he : v = a*u) (hu : ∀ p : ℕ, p.Prime → p ∣ u → 16*Z < p)
    (hw : movingWeight i v ≠ 0) (hb : R < b) (hx : v*b ≤ N*N+2*N)
    (hr : N^159 < (R+1)^140*(i+1)^120) :
    u.primeFactorsList.length ≤ 5 := by
  subst v
  have ha := Nat.pos_of_mul_pos_right hv
  have h0 := Nat.pos_of_mul_pos_left hv
  have hp := moving_quotient_power (moving_active_head hi ha hu hw) hb hx h0
    (Nat.succ_pos i) hr
  refine primeFactorsList_length_le_of_lt_pow h0 hu
    (moving_sixth_horizon hn (Nat.zero_lt_of_lt hi) ht ?_)
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _
    (by positivity : 0 < (i+1)^20))) hp

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
