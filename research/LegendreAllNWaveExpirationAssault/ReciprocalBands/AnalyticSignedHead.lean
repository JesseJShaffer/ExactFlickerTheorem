import AnalyticBandReserve
import ReciprocalBandBalance
import LegendreClosure.KorialFTDMFilterBank

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open LegendreClosure.KorialFTDMFilterBank

noncomputable section

variable {N y z p x : ℕ}

/-- The late prime labels stay fixed while the earlier bank grows. -/
def headGain (b : ℕ) : ℝ := ∏ r ∈ pulseBank b, (r:ℝ)/(r-1)
def screenSum (N b : ℕ) (f : ℕ → ℝ) :=
  ∑ x ∈ shellSet N with isZRough b x, f x

/-- Each frequency is read on its own predecessor carrier. -/
def signedChange (N p : ℕ) (f : ℕ → ℝ) : ℝ :=
  headGain (p-1) / (p-1:ℝ) *
    screenSum N (p-1) (fun x => (wOrthZ p x:ℝ)*f x)

theorem gain_pos (b : ℕ) : 0 < headGain b := by
  apply prod_pos
  intro p hp
  have h : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
  exact div_pos (by linarith) (by linarith)

theorem head_step (b : ℕ) :
    pulseBank (b+1) = if (b+1).Prime then insert (b+1) (pulseBank b) else pulseBank b := by
  ext q
  by_cases hp : (b+1).Prime
  · simp only [ite_eq_left hp,pulseBank,mem_insert,mem_filter,mem_Icc]
    constructor
    · rintro ⟨⟨h,h'⟩,e⟩
      exact (lt_or_eq_of_le h').elim (fun a => Or.inr ⟨⟨h,Nat.le_of_lt_succ a⟩,e⟩) Or.inl
    · rintro (rfl|⟨⟨h,h'⟩,e⟩)
      · exact ⟨⟨hp.two_le,le_rfl⟩,hp⟩
      exact ⟨⟨h,Nat.le_succ_of_le h'⟩,e⟩
  simp only [ite_eq_right hp,pulseBank,mem_filter,mem_Icc]
  exact ⟨fun ⟨⟨h,h'⟩,e⟩ => ⟨⟨h, Nat.le_of_lt_succ
      (lt_of_le_of_ne h' (fun he => hp (he ▸ (show q.Prime from e) : (Nat.succ b).Prime)))⟩,e⟩,
    fun ⟨⟨h,h'⟩,e⟩ => ⟨⟨h,Nat.le_succ_of_le h'⟩,e⟩⟩

theorem head_change_exact (N b : ℕ) (f : ℕ → ℝ) :
    headGain b * screenSum N b f =
      headGain (b+1) * screenSum N (b+1) f +
        if (b+1).Prime then signedChange N (b+1) f else 0 := by
  have he := head_step b
  by_cases h : (b+1).Prime
  · rw [ite_eq_left h] at he ⊢
    have hw : b+1 ∉ pulseBank b := fun h =>
      (Nat.lt_succ_self b).not_ge (mem_Icc.mp (mem_filter.mp h).1).2
    have hg : headGain (b+1) = ((b+1:ℕ):ℝ) / ((b+1:ℕ)-1:ℝ) * headGain b :=
      by unfold headGain; rw [he,prod_insert hw]
    have hd : 0 < ((b+1:ℕ):ℝ)-1 := sub_pos.mpr (by exact_mod_cast h.one_lt)
    push_cast at hd
    have hb : 0 < (b:ℝ) := by linarith
    rw [hg,signedChange,Nat.add_sub_cancel]
    unfold screenSum
    simp only [sum_filter,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have hr : isZRough (b+1) x ↔ isZRough b x ∧ ¬(b+1) ∣ x := by
      simp only [isZRough,he,forall_mem_insert,and_comm]
    rw [wOrthZ_eq_ite_dvd]
    by_cases e : isZRough b x
    · by_cases d : (b+1) ∣ x
      · rw [ite_eq_left e,ite_eq_right (show ¬isZRough (b+1) x from
          fun he => (hr.mp he).2 d),ite_eq_left d]
        simp only [ite_eq_left e]
        push_cast
        field_simp
        ring
      rw [ite_eq_left e,ite_eq_left (hr.mpr ⟨e,d⟩),ite_eq_right d]
      simp only [ite_eq_left e]
      push_cast
      field_simp
      ring
    rw [ite_eq_right e,ite_eq_right (show ¬isZRough (b+1) x from fun he => e (hr.mp he).1)]
    simp only [ite_eq_right e, mul_zero,add_zero]
  rw [ite_eq_right h] at he ⊢
  have eq : (shellSet N).filter (isZRough (b+1)) = (shellSet N).filter (isZRough b) :=
    filter_congr (by intro i _; simp only [isZRough,he])
  rw [add_zero,screenSum,screenSum,eq]
  simp only [headGain,he]

/-- Exact signed projection on every physical shell. -/
theorem total_head_change (N b : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ shellSet N, f x) = headGain b * screenSum N b f +
      ∑ p ∈ pulseBank b, signedChange N p f := by
  induction b with
  | zero =>
    have he : pulseBank 0 = ∅ := by simp [pulseBank]
    simp [headGain,screenSum,isZRough,he]
  | succ b ih =>
    rw [ih,head_change_exact,head_step]
    have hw : b+1 ∉ pulseBank b := fun h =>
      (Nat.lt_succ_self b).not_ge (mem_Icc.mp (mem_filter.mp h).1).2
    by_cases h : (b+1).Prime
    · rw [ite_eq_left h,ite_eq_left h,sum_insert hw,add_assoc]
    rw [ite_eq_right h,ite_eq_right h,add_zero]

theorem paid_band_score (hx : x ∈ shellSet N) (hc : isZRough y x)
    (he : N < (y+1)*(z+1)) (hu : N*N+2*N < (z+1)^3) :
    bandValue y z x + missedLowerRepeats z x = if x.Prime then 1 else 0 := by
  have hf : lateLow y z x = lowerBand z x := by
    apply filter_true_of_mem
    intro p hp
    obtain ⟨pp,_,dp⟩ := (proper_read_on_shell hx).mp (mem_filter.mp hp).1
    exact above_bank_iff.mp hc p pp dp
  have h := congrArg (Nat.cast (R := ℝ)) (reciprocal_band_account hx hc he hu)
  push_cast at h
  rw [bandValue,hf]
  linarith only [h]

/-- This holds unconditionally for each shell. The single signed sum keeps all
    late labels coupled when stripping successive earlier sources. -/
theorem prime_mass_and_head_change (hy : 2 ≤ y) (h : y ≤ z) (hn : y ≤ N)
    (he : N < (y+1)*(z+1)) (hu : N*N+2*N < (z+1)^3) :
    2*(N:ℝ)*(1 - Real.log (Real.log N / Real.log y) - 4/Real.log y) +
      (∑ x ∈ shellSet N, mixCredit y z x) +
      headGain y * screenSum N y (fun x => (missedLowerRepeats z x:ℝ)) ≤
    headGain y * (((shellSet N).filter Nat.Prime).card:ℝ) +
      ∑ p ∈ pulseBank y, signedChange N p (bandValue y z) := by
  have h0 := full_shell_band_reserve hy h hn
  rw [total_head_change N y (bandValue y z)] at h0
  have hf : ((shellSet N).filter (isZRough y)).filter Nat.Prime =
      (shellSet N).filter Nat.Prime := by
    ext x
    simp only [mem_filter]
    refine ⟨fun ⟨⟨a,_⟩,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨⟨a,above_bank_iff.mpr ?_⟩,b⟩⟩
    intro p hp hd
    rw [(Nat.prime_dvd_prime_iff_eq hp b).mp hd]
    exact (hn.trans (show N ≤ N*N by nlinarith)).trans_lt (mem_Ioc.mp a).1
  have hf' : screenSum N y (bandValue y z) +
      screenSum N y (fun x => (missedLowerRepeats z x:ℝ)) =
      (((shellSet N).filter Nat.Prime).card:ℝ) := by
    rw [← hf,card_filter,Nat.cast_sum,screenSum,screenSum,← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    push_cast
    exact paid_band_score (mem_filter.mp hx).1 (mem_filter.mp hx).2 he hu
  linarith only [h0,congrArg (fun a : ℝ => headGain y * a) hf']

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
