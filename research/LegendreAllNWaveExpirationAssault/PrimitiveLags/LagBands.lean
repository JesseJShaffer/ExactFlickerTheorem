import LagCover
import DilatedSheet

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N L p : ℕ}

theorem lag_block_bound (hp : 4 ≤ p) (hL : 0 < L) (hl : L^3 ≤ p) (hn : p*p ≤ N) :
    L^4 * (dilatedSheet N p).card ≤ 5*N := by
  have h6 : L^6 ≤ p*p := by
    rw [show 6=3+3 by rfl,pow_add]
    exact Nat.mul_le_mul hl hl
  have h4 : L^4 ≤ p*L := by rw [pow_succ]; exact Nat.mul_le_mul_right _ hl
  have h1 : L^4 * (N/(p*L)+1) ≤ 2*N := by
    rw [mul_add,mul_one]
    have he := (Nat.mul_le_mul_right (N/(p*L)) h4).trans (Nat.mul_div_le ..)
    linarith only [he,(Nat.pow_le_pow_right hL (by norm_num : 4 ≤ 6)).trans (h6.trans hn)]
  have h2 : L^6 * (2*N/(p*p)+1) ≤ 3*N := by
    rw [mul_add,mul_one]
    have he := (Nat.mul_le_mul_right (2*N/(p*p)) h6).trans (Nat.mul_div_le ..)
    linarith only [he,h6,hn]
  refine (Nat.mul_le_mul_left _ (lag_sheet_price hp hL N)).trans ?_
  linarith only [h1,h2]

theorem lag_band_total (hL : 2 ≤ L) (S : Finset ℕ)
    (hs : ∀ p ∈ S, L^3 ≤ p ∧ p*p ≤ N) (hu : ∀ p ∈ S, p < (2*L)^3) :
    L * (∑ p ∈ S, (dilatedSheet N p).card) ≤ 40*N := by
  have hh : S.card ≤ (2*L)^3 :=
    (card_le_card (show S ⊆ range ((2*L)^3) from
      fun p hp => mem_range.mpr (hu p hp))).trans_eq (card_range _)
  have he (p : ℕ) (hp : p ∈ S) :
      L^4 * (dilatedSheet N p).card ≤ 5*N := by
    obtain ⟨hl,hn⟩ := hs p hp
    have h : 4 ≤ p := (show 4 ≤ (2:ℕ)^3 by norm_num).trans
      ((Nat.pow_le_pow_left hL _).trans hl)
    exact lag_block_bound h (by linarith) hl hn
  have h := sum_le_sum he
  rw [←mul_sum,sum_const,smul_eq_mul] at h
  have h0 : 0 < L := by linarith
  apply Nat.le_of_mul_le_mul_left _ (show 0 < L^3 by positivity)
  linarith only [h,Nat.mul_le_mul_right (5*N) hh]

/-- No assumption of primality. Doubling L advances the divisor threshold from L³ to 8L³. -/
theorem lag_tail_total (hL : 2 ≤ L) (S : Finset ℕ)
    (hs : ∀ p ∈ S, L^3 ≤ p ∧ p*p ≤ N) :
    L * (∑ p ∈ S, (dilatedSheet N p).card) ≤ 80*N := by
  suffices ∀ j L : ℕ, 2 ≤ L → ∀ A : Finset ℕ, (∀ p ∈ A, L^3 ≤ p ∧ p*p ≤ N) →
      (∀ p ∈ A, p < (2^j*L)^3) →
      L * (∑ p ∈ A, (dilatedSheet N p).card) ≤ 80*N by
    apply this N L hL S hs
    intro p hp
    have hp0 := (hs p hp).1
    have hL0 : 0<L := by linarith
    have hp1 : 0 < p := lt_of_lt_of_le (by positivity) hp0
    have hm := (Nat.le_mul_of_pos_right p hp1).trans (hs p hp).2
    have hh : p < 2^N*L := (hm.trans_lt Nat.lt_two_pow_self).trans_le
      (Nat.le_mul_of_pos_right _ (by linarith))
    exact hh.trans_le (Nat.le_self_pow (by norm_num : 3≠0) _)
  intro j
  induction j with
  | zero =>
    intro L _ S hs hu
    have h0 : S=∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
      (hs p hp).1.not_gt (by simpa using hu p hp)
    simp [h0]
  | succ j ih =>
    intro L hl S hs hu
    have h1 := lag_band_total (N:=N) hl (S.filter fun p => p < (2*L)^3)
      (fun _ hp => hs _ (mem_filter.mp hp).1) (fun _ hp => (mem_filter.mp hp).2)
    have h2 := ih (2*L) (by linarith) (S.filter fun p => ¬p < (2*L)^3)
      (fun _ hp => ⟨le_of_not_gt (mem_filter.mp hp).2,(hs _ (mem_filter.mp hp).1).2⟩)
      (fun _ hp => by simpa only [pow_succ,mul_assoc] using hu _ (mem_filter.mp hp).1)
    rw [←sum_filter_add_sum_filter_not S (fun p => p < (2*L)^3)]
    linarith only [h1,h2]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
