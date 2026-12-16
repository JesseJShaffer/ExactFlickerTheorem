import ExactSpecies.SignedRSC_CarrierBridge
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion ExactSpecies.SignedRSC_CarrierBridge
variable {n W L U m q : ℕ}

def unitStrikes (W L U m : ℕ) :=
  (powerStrikeInterval L U m).filter (fun x => x.Coprime W)

noncomputable def strikeError (W L U m : ℕ) : ℚ :=
  (unitStrikes W L U m).card - ((U:ℚ)-L)*W.totient/(W*m:ℚ)

theorem strike_error_start (hl : L ≤ U) (hm : 0 < m) :
    |strikeError 1 L U m| ≤ 1 := by
  have he : unitStrikes 1 L U m = powerStrikeInterval L U m := by simp [unitStrikes]
  rw [strikeError,he,powerStrikeInterval_card_eq_floor_diff hl hm,
    Nat.cast_sub (Nat.div_le_div_right hl),Nat.totient_one,Nat.cast_one,mul_one,one_mul]
  have hm' : (0:ℚ) < m := Nat.cast_pos.mpr hm
  have e (x : ℕ) : (x:ℚ) = m*(x/m:ℕ)+(x%m:ℕ) := by
    exact_mod_cast (Nat.div_add_mod x m).symm
  have he' : ((U/m:ℕ):ℚ) - (L/m:ℕ) - ((U:ℚ)-L)/m =
      (((L%m:ℕ):ℚ) - (U%m:ℕ))/m := by
    apply mul_right_cancel₀ hm'.ne'
    rw [sub_mul,div_mul_cancel₀ _ hm'.ne',div_mul_cancel₀ _ hm'.ne']
    linarith only [e U,e L]
  rw [he',abs_le,le_div_iff₀ hm',div_le_iff₀ hm']
  have h (x : ℕ) : (0:ℚ) ≤ (x%m:ℕ) ∧ ((x%m:ℕ):ℚ) ≤ m :=
    ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (Nat.mod_lt x hm).le⟩
  constructor <;> linarith only [h L,h U]

theorem strikes_promote (hp : q.Prime) (hc : m.Coprime q) (W L U : ℕ) :
    (unitStrikes (q*W) L U m).card + (unitStrikes W L U (q*m)).card =
      (unitStrikes W L U m).card := by
  let S := unitStrikes W L U m
  have h1 : unitStrikes (q*W) L U m = S.filter (fun x => ¬ q ∣ x) := by
    ext x
    simp only [S,unitStrikes,mem_filter,Nat.coprime_mul_iff_right,
      Nat.coprime_comm (m := q) (n := x),hp.coprime_iff_not_dvd]
    tauto
  have h2 : unitStrikes W L U (q*m) = S.filter (q ∣ ·) := by
    ext x
    simp only [S,unitStrikes,powerStrikeInterval,mem_filter]
    have he : q*m ∣ x ↔ q ∣ x ∧ m ∣ x :=
      ⟨fun d => ⟨(dvd_mul_right _ _).trans d,(dvd_mul_left _ _).trans d⟩,
        fun h => hc.symm.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    rw [he]
    tauto
  rw [h1,h2,add_comm,card_filter_add_card_filter_not]

theorem strike_error_step (hp : q.Prime) (hf : ¬ q ∣ W) (hc : m.Coprime q)
    (hw : 0 < W) (hm : 0 < m) (L U : ℕ) :
    strikeError (q*W) L U m = strikeError W L U m - strikeError W L U (q*m) := by
  have h := congrArg (Nat.cast (R := ℚ)) (strikes_promote hp hc W L U)
  rw [Nat.cast_add] at h
  have hw' : (0:ℚ) < W := Nat.cast_pos.mpr hw
  have hm' : (0:ℚ) < m := Nat.cast_pos.mpr hm
  have hq : (0:ℚ) < q := Nat.cast_pos.mpr hp.pos
  unfold strikeError
  rw [← h,Nat.totient_mul (hp.coprime_iff_not_dvd.mpr hf),Nat.totient_prime hp]
  push_cast [Nat.cast_sub hp.one_le]
  have hs : (0:ℚ) < q*(W:ℚ)*m := mul_pos (mul_pos hq hw') hm'
  let Z := ((U:ℚ)-L)*W.totient
  apply mul_right_cancel₀ hs.ne'
  rw [sub_mul,div_mul_cancel₀ _ hs.ne']
  linarith only [div_mul_cancel₀ Z (mul_pos hw' (mul_pos hq hm')).ne',
    congrArg (fun x : ℚ => x*q) (div_mul_cancel₀ Z (mul_pos hw' hm').ne')]

theorem strike_error_generated (n : ℕ) (hl : L ≤ U) (hm : 0 < m)
    (hc : m.Coprime (genPrimorial n)) :
    |strikeError (genPrimorial n) L U m| ≤ (2:ℚ)^(n+1) := by
  induction n generalizing m with
  | zero =>
    rw [genPrimorial_zero] at *
    rw [show 2 = 2*1 from rfl, strike_error_step Nat.prime_two Nat.prime_two.not_dvd_one hc
      Nat.one_pos hm]
    refine (abs_sub _ _).trans ?_
    refine (add_le_add (strike_error_start hl hm) (strike_error_start hl (Nat.mul_pos Nat.prime_two.pos hm))).trans_eq (by norm_num)
  | succ n ih =>
    rw [genPrimorial_succ] at hc ⊢
    obtain ⟨hq,hw⟩ := Nat.coprime_mul_iff_right.mp hc
    have hp := genPrimeAt_prime (n+1)
    have hf : ¬ genPrimeAt (n+1) ∣ genPrimorial n := fun h =>
      (genPrimeAt_strictMono (Nat.lt_succ_self n)).not_ge
        (((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 _ hp).mp h)
    rw [strike_error_step hp hf hq (by linarith [genPrimorial_two_le n]) hm,pow_succ]
    refine (abs_sub _ _).trans ?_
    rw [mul_two]
    exact add_le_add (ih hm hw) (ih (Nat.mul_pos hp.pos hm) ((hp.coprime_iff_not_dvd.mpr hf).mul_left hw))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
