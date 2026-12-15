import Goldbach.Research.LegendreWaveSurvival.CrestRungs
import Goldbach.Research.LegendreWaveSurvival.VerticalCrest
import Goldbach.Research.LegendreWaveSurvival.WaveBirthDemand

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

/-- The upper cost of a prefix of s complete turns, including the
one unpaired endpoint of the telescope. -/
theorem crest_prefix {s : ℕ} (hs : 0 < s) :
    crestValue (30*s) ≤ 2^(40*s) * s^31 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have h := (crest_growth (i := 1) (by norm_num) k).2
  rw [one_pow,mul_one,add_comm 1 k] at h
  have he : crestValue (30*1) ≤ 2^40 := by
    apply Nat.le_of_mul_le_mul_left _ (crestBase_pos (30*1))
    rw [crest_eq]
    norm_num [crestTop,crestBase,Nat.factorial]
  have hb : riseRate ≤ 2^40 := by norm_num [riseRate]
  rw [pow_mul,pow_succ']
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul he (Nat.pow_le_pow_left hb _)))

theorem crest_lower {i k : ℕ} (hi : 0 < i) (hki : k ≤ i) :
    crestValue (30*i) * 2^(39*k) ≤ crestValue (30*(i+k)) * 2^31 := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hi 31)
  have h : i+k ≤ 2*i := by linarith
  have hl : 2^(39*k) ≤ riseRate^k := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num [riseRate]) _
  rw [mul_assoc _ (2^31),← mul_pow]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)).trans
    ((crest_growth hi k).1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)))

theorem square_bin {i : ℕ} (hi : 22 ≤ i) : 3600*(i+1)^2 ≤ 2^i := by
  induction i, hi using Nat.le_induction with
  | base => norm_num
  | succ i hi ih =>
    rw [pow_succ 2 i]
    nlinarith only [hi, ih]

/-- This discrete height estimate is also valid between successive powers of two. -/
theorem high_tower_budget (w : ℕ) (hw : 2200 ≤ w) :
    let X := 1050*w
    2^31 * X^(X.sqrt+31) < 2^(23*w) := by
  intro X
  let r := X.sqrt
  let i := r / 60
  have hr : 1500 ≤ r := Nat.le_sqrt.mpr (by unfold X; linarith)
  have hi : 22 ≤ i := (Nat.le_div_iff_mul_le (by norm_num : 0 < 60)).mpr (by linarith)
  have hx : X ≤ 2^i := by
    have hu : X < (r+1)*(r+1) := Nat.sqrt_lt.mp (Nat.lt_succ_self _)
    have hk : r < (i+1)*60 := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 60)).mp
      (Nat.lt_succ_self i)
    exact (show X ≤ 3600*(i+1)^2 by nlinarith only [hu,hk]).trans (square_bin hi)
  have he : 31+i*(r+31) < 23*w := by
    have hu : r*r ≤ 1050*w := Nat.sqrt_le X
    have hl : i*60 ≤ r := Nat.div_mul_le_self r 60
    nlinarith only [hr,hu,hl,Nat.mul_le_mul_right (r+31) hl]
  calc
    _ ≤ 2^31*(2^i)^(r+31) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _)
    _ = 2^(31+i*(r+31)) := by rw [← pow_mul,← pow_add]
    _ < _ := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mpr he

theorem turn_room {s w : ℕ} (hw : 2200 ≤ w) (hs : 0 < s) (hu : s ≤ 5*w) :
    let Y := 210*s
    Y^Y.sqrt * crestValue (Y/7) * 4^(Y/42) * 2^31 < 2^(39*(7*w)) := by
  intro Y
  let X := 1050*w
  have hy : Y ≤ X := by unfold Y X; linarith
  have hx : 0 < X := lt_of_lt_of_le (Nat.mul_pos (by norm_num) hs) hy
  have hc : Y/7 = 30*s := Nat.div_eq_of_eq_mul_left (by norm_num) (by unfold Y; ring)
  have hd : Y/42 = 5*s := Nat.div_eq_of_eq_mul_left (by norm_num) (by unfold Y; ring)
  have hg : Y^Y.sqrt ≤ X^X.sqrt :=
    (Nat.pow_le_pow_left hy _).trans (Nat.pow_le_pow_right hx (Nat.sqrt_le_sqrt hy))
  have hj : crestValue (Y/7) ≤ 2^(40*s)*X^31 := by
    rw [hc]
    exact (crest_prefix hs).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (show s ≤ X by unfold X; linarith) _))
  rw [hd,show (4:ℕ) = 2^2 by norm_num,← pow_mul]
  calc
    _ ≤ X^X.sqrt * (2^(40*s)*X^31) * 2^(2*(5*s)) * 2^31 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hg hj))
    _ = 2^31 * X^(X.sqrt+31) * 2^(40*s+2*(5*s)) := by
      rw [pow_add,pow_add]; ac_rfl
    _ < 2^(23*w)*2^(40*s+2*(5*s)) :=
      Nat.mul_lt_mul_of_pos_right (high_tower_budget w hw) (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by linarith)

/-- Past the initial dyadic block the crest and the total possible earlier
tower growth conflict throughout the whole next band. -/
theorem live_turns {i w : ℕ} (hw : 2200 ≤ w) (hl : w ≤ i) (hu : i ≤ 4*w) :
    ∃ p : ℕ, 210*i < p ∧ p ≤ 210*(i+w) ∧ p.Prime := by
  by_contra! hd
  have hi : 0 < i := by linarith
  have h : 0 < i+w := by linarith
  have hX := crest_pos (210*i)
  have hd' := dead_demand (Nat.mul_le_mul_left 210 (Nat.le_add_right i w))
    (Nat.mul_pos (by norm_num) h) hd
  have hr := turn_room hw h (by linarith)
  have he := crest_lower (Nat.mul_pos (by norm_num : 0 < 7) hi) (Nat.mul_le_mul_left 7 hl)
  rw [← mul_add,← mul_assoc 30 7 i,← mul_assoc 30 7 (i+w), show (30:ℕ)*7 = 210 by norm_num] at he
  have hg := he.trans (Nat.mul_le_mul_right _ hd')
  rw [mul_assoc (crestValue (210*i)) _ (crestValue _),
      mul_assoc (crestValue (210*i)) _ (4^_),mul_assoc (crestValue (210*i)) _ (2^31)] at hg
  exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left hr hX)) hg

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
