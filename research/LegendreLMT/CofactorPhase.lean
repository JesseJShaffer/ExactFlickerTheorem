module

public import ShadowStep

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT

open ZeroOracleShadowWeaveAndKorialCalculusBridge
open LegendreHeadAlignedPulseAndPhaseFreeWideBridge
set_option autoImplicit false
@[expose] public section

/-- The signed cofactor weight is an explicit combination of native divisor pulses. -/
theorem crest_jump_eq_pulses {j : ℕ} (hj : 1 ≤ j) :
    crest30 j - crest30 (j-1) =
      1 - b_pulse_z j 2 - b_pulse_z j 3 - b_pulse_z j 5 + b_pulse_z j 30 := by
  have cast : ((j-1 : ℕ) : ℤ) = (j : ℤ)-1 := by
    simpa only [Nat.cast_one] using Int.ofNat_sub hj
  simp only [crest30, b_pulse_z, Int.natCast_ediv, cast]
  push_cast
  ring

/-- On a physical row clearing 2, 3 and 5, every positive quotient fires a +1 jump. -/
theorem clear_row_cofactor_jump {x p : ℕ} (hx : 1 ≤ x) (hp : 0 < p) (hd : p ∣ x)
    (hc : headClearPred 5 x) : crest30 (x/p) - crest30 (x/p-1) = 1 := by
  have pos : 1 ≤ x/p := (Nat.le_div_iff_mul_le hp).mpr (by simpa using Nat.le_of_dvd hx hd)
  have dc : x/p ∣ x := ⟨p, (Nat.div_mul_cancel hd).symm⟩
  have miss (q : ℕ) (hq : q.Prime) (hq5 : q ≤ 5) : ¬ q ∣ x/p :=
    fun e => hc q hq hq5 (dvd_trans e dc)
  have a := miss 2 (by norm_num) (by norm_num)
  have b := miss 3 (by norm_num) (by norm_num)
  have c := miss 5 (by norm_num) (by norm_num)
  have d : ¬ 30 ∣ x/p := fun e => a (dvd_trans (by norm_num : 2 ∣ 30) e)
  rw [crest_jump_eq_pulses pos, (b_pulse_z_eq_zero_iff_not_dvd pos (by norm_num)).mpr a,
    (b_pulse_z_eq_zero_iff_not_dvd pos (by norm_num)).mpr b,
    (b_pulse_z_eq_zero_iff_not_dvd pos (by norm_num)).mpr c,
    (b_pulse_z_eq_zero_iff_not_dvd pos (by norm_num)).mpr d]
  norm_num

/-- At one physical source p, sum only cofactor addresses j>J with L<jp≤U. -/
def clippedJumps (L U J p : ℕ) : ℤ :=
  ∑ k ∈ Finset.Ico (max J (L/p)) (U/p), (crest30 (k+1) - crest30 k)

/-- Every bounded integer factorial crest controls every clipped signed source by its range. -/
theorem bounded_crest_clip (f : ℕ → ℤ) {low high : ℤ} (hf : ∀ j, low ≤ f j ∧ f j ≤ high)
    (a b : ℕ) : |∑ k ∈ Finset.Ico a b, (f (k+1)-f k)| ≤ high-low := by
  by_cases hab : a ≤ b
  · rw [Finset.sum_Ico_sub _ hab, abs_le]
    constructor <;> linarith [(hf a).1, (hf a).2, (hf b).1, (hf b).2]
  · rw [Finset.Ico_eq_empty_of_le (le_of_not_ge hab), Finset.sum_empty, abs_zero]
    linarith [(hf a).1, (hf a).2]

theorem clippedJumps_telescope (L U J p : ℕ) :
    clippedJumps L U J p =
      crest30 (U/p) - crest30 (min (U/p) (max J (L/p))) := by
  by_cases h : max J (L/p) ≤ U/p
  · rw [clippedJumps, Finset.sum_Ico_sub _ h, min_eq_right h]
  · have le : U/p ≤ max J (L/p) := by linarith
    simp only [clippedJumps, Finset.Ico_eq_empty_of_le le, Finset.sum_empty, min_eq_left le,
      sub_self]

theorem abs_clippedJumps_le_one (L U J p : ℕ) : |clippedJumps L U J p| ≤ 1 := by
  rw [clippedJumps_telescope]
  rcases crest_values (U/p) with a | a <;>
    rcases crest_values (min (U/p) (max J (L/p))) with b | b <;> rw [a,b] <;> norm_num

/-- Every source has at most one excess positive strike on any physical cofactor clip. -/
theorem positive_strikes_le_negative_succ (L U J p : ℕ) :
    let C := Finset.Ico (max J (L/p)) (U/p)
    let jump := fun k => crest30 (k+1) - crest30 k
    (C.filter (fun k => jump k = 1)).card ≤ (C.filter (fun k => jump k = -1)).card + 1 := by
  intro C jump
  have signed (k : ℕ) : jump k =
      (if jump k = 1 then (1 : ℤ) else 0) - (if jump k = -1 then 1 else 0) := by
    dsimp only [jump]
    rcases crest_values (k+1) with a | a <;>
      rcases crest_values k with b | b <;> norm_num [a,b]
  have count : clippedJumps L U J p =
      ((C.filter (fun k => jump k = 1)).card : ℤ) - (C.filter (fun k => jump k = -1)).card := by
    change (∑ k ∈ C, jump k) = _
    calc
      _ = ∑ k ∈ C, ((if jump k = 1 then (1 : ℤ) else 0) - (if jump k = -1 then 1 else 0)) :=
        Finset.sum_congr rfl (fun k _ => signed k)
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  have bound := (abs_le.mp (abs_clippedJumps_le_one L U J p)).2
  rw [count] at bound
  linarith

/-- A fixed pair product above N supports at most one odd remaining factor in the shell. -/
theorem shell_odd_cofactor_unique {N d r s : ℕ} (hd : N < d) (hr : Odd r) (hs : Odd s)
    (ha : d*r ∈ shellIoc N) (hb : d*s ∈ shellIoc N) : r = s := by
  obtain ⟨lr, ur⟩ := Finset.mem_Ioc.mp ha
  obtain ⟨ls, us⟩ := Finset.mem_Ioc.mp hb
  have top : (N+1)*(N+1)-1 = N*N+2*N := by
    have e : (N+1)*(N+1) = N*N+2*N+1 := by ring
    rw [e, Nat.add_sub_cancel]
  rw [top] at ur us
  obtain ⟨a, ea⟩ := hr
  obtain ⟨b, eb⟩ := hs
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · have ab : a < b := by linarith
    have mul := Nat.mul_le_mul_left d (show r+2 ≤ s by linarith [Nat.succ_le_of_lt ab])
    nlinarith
  · have ba : b < a := by linarith
    have mul := Nat.mul_le_mul_left d (show s+2 ≤ r by linarith [Nat.succ_le_of_lt ba])
    nlinarith

theorem clippedJumps_vanish {L U J p : ℕ} (hp : U/(J+1) < p) : clippedJumps L U J p = 0 := by
  have pos : 0 < p := (Nat.zero_le _).trans_lt hp
  have lt : U/p < J+1 := (Nat.div_lt_iff_lt_mul pos).mpr (by
    simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul (Nat.succ_pos J)).mp hp)
  rw [clippedJumps_telescope, min_eq_left (le_trans (by linarith : U/p ≤ J) (le_max_left _ _)),
    sub_self]

/-- Uniform signed tail bound for any finite source set and nonnegative integral weights. -/
theorem weighted_tail_bound (L U J : ℕ) (S : Finset ℕ) (w : ℕ → ℤ)
    (hw : ∀ p ∈ S, 0 ≤ w p) :
    |∑ p ∈ S, w p * clippedJumps L U J p| ≤ ∑ p ∈ S.filter (· ≤ U/(J+1)), w p := by
  classical
  rw [Finset.sum_filter]
  calc
    _ ≤ ∑ p ∈ S, |w p * clippedJumps L U J p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      by_cases included : p ≤ U/(J+1)
      · rw [ite_eq_left included, abs_mul, abs_of_nonneg (hw p hp)]
        simpa using mul_le_mul_of_nonneg_left (abs_clippedJumps_le_one L U J p) (hw p hp)
      · rw [ite_eq_right included, clippedJumps_vanish (lt_of_not_ge included), mul_zero, abs_zero]

/-- The retained physical labels split according to multiplicity, including repeated prime factors. -/
theorem signed_residual_partition {ι : Type*} (S : Finset ι) (multiplicity : ι → ℕ)
    (weight : ι → ℤ) (h : ∀ i ∈ S, multiplicity i = 1 ∨ multiplicity i = 2) :
    ∑ i ∈ S, weight i =
      ∑ i ∈ S.filter (fun i => multiplicity i = 1), weight i +
      ∑ i ∈ S.filter (fun i => multiplicity i = 2), weight i := by
  have hf : S.filter (fun i => ¬ multiplicity i = 1) =
      S.filter (fun i => multiplicity i = 2) := by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨mem, notOne⟩
      exact ⟨mem, (h i mem).resolve_left notOne⟩
    · rintro ⟨mem, two⟩
      exact ⟨mem, by simp [two]⟩
  rw [← hf, Finset.sum_filter_add_sum_filter_not]

/-- The rational normal equations give a global energy certificate on a finite crest. -/
theorem crest_stationary_variation {ι : Type*} (S : Finset ι) (height variation : ι → ℚ)
    (orthogonal : ∑ i ∈ S, height i * variation i = 0) :
    ∑ i ∈ S, (height i + variation i)^2 =
      ∑ i ∈ S, (height i)^2 + ∑ i ∈ S, (variation i)^2 := by
  calc
    _ = ∑ i ∈ S, (height i)^2 +
        2 * (∑ i ∈ S, height i * variation i) + ∑ i ∈ S, (variation i)^2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    _ = _ := by rw [orthogonal, mul_zero, add_zero]

/-- A positive singleton cover pays at least one unit on each ordered triple. -/
theorem singleton_cover_triple {t a b c : ℚ} (ht : 2 < 3*t) (budget : a+b+c ≤ 2) :
    1 ≤ (max 0 (t-a) + max 0 (t-b) + max 0 (t-c))/(3*t-2) := by
  apply (le_div_iff₀ (sub_pos.mpr ht)).mpr
  linarith [le_max_right (0 : ℚ) (t-a), le_max_right (0 : ℚ) (t-b), le_max_right (0 : ℚ) (t-c)]

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT
