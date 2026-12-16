import CombRead
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PowerBitmapAndBackfillClock
variable {k N b p R L U : ℕ}

def stripBill (N b R T : ℕ) :=
  ∑ p ∈ gapPrimes R T, (strikeOn (headRows N b) p).card

/-- The same octave estimate applies both to the labels and to their reciprocal addresses. -/
theorem strip_card {S : Finset ℕ} {u : ℕ → ℕ} (hl : L ≤ U)
    (hin : Set.InjOn u S) (hm : ∀ x ∈ S, u x ∈ Ioc L U)
    (hd : ∀ x ∈ S, ∀ p : ℕ, p.Prime → p ∣ u x → 2^k < p) :
    (k+2)^2*S.card ≤ 2*(k+2)*(U-L)+16*(2^k)^2 := by
  have h := octave_read (f:=fun _ => (1:ℤ)) hl hin hm hd
  simp only [sum_const,one_pow,nsmul_eq_mul,mul_one] at h
  rcases S.eq_empty_or_nonempty with hS|hS
  · simp [hS]
  have hh : ((k:ℤ)+2)^2*S.card ≤ 2*(k+2)*((U:ℤ)-L)+16*(2^k:ℤ)^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < (S.card:ℤ) by exact_mod_cast card_pos.mpr hS)
    linarith only [h]
  rw [←Nat.cast_sub hl] at hh
  exact_mod_cast hh

theorem strip_keys (hk : 14 ≤ k) (hr : (2^k)^2 ≤ R) :
    (k+2)*(gapPrimes R (2*R)).card ≤ 3*R := by
  have he := strip_card (S:=gapPrimes R (2*R)) (u:=fun i => i)
    (by linarith : R ≤ 2*R) (fun _ _ _ _ h => h) (fun _ h => (mem_filter.mp h).1)
    (k:=k) (fun x hx p hp hd => by
      have e := (Nat.prime_dvd_prime_iff_eq hp (mem_filter.mp hx).2).mp hd
      rw [e]
      exact lt_of_le_of_lt ((Nat.le_self_pow (by norm_num : 2 ≠ 0) _).trans hr)
        (mem_Ioc.mp (mem_filter.mp hx).1).1)
  rw [show 2*R-R=R by rw [two_mul,Nat.add_sub_cancel]] at he
  apply le_of_mul_le_mul_left _ (show 0 < k+2 by positivity)
  linarith only [he,hr,Nat.mul_le_mul_right R hk]

theorem strip_column (hk : 14 ≤ k) (hb : 2^k ≤ b) (hp : 0 < p)
    (hscale : p*(2^k)^2 ≤ N) :
    (k+2)*p*(strikeOn (headRows N b) p).card ≤ 7*N := by
  let L := N*N
  let U := N*N+2*N
  let S := strikeOn (headRows N b) p
  have heq (x : ℕ) (h : x ∈ S) : p*(x/p)=x := Nat.mul_div_cancel' (mem_filter.mp h).2
  have hpos : p ≤ N := (Nat.le_mul_of_pos_right _ (by positivity)).trans hscale
  have hl : L/p ≤ U/p := Nat.div_le_div_right (Nat.le_add_right ..)
  have hin : Set.InjOn (fun x => x/p) S := by
    intro x hx y hy h
    exact (heq x hx).symm.trans ((congrArg (p*·) h).trans (heq y hy))
  have hm (x) (h : x ∈ S) : x/p ∈ Ioc (L/p) (U/p) := by
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp h).1).1
    refine mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hp).mpr ?_,Nat.div_le_div_right h2⟩
    rwa [mul_comm,heq x h]
  have hd : ∀ x ∈ S, ∀ q : ℕ, q.Prime → q ∣ x/p → 2^k < q :=
    fun x h q hq hd => hb.trans_lt (above_bank_iff.mp (mem_filter.mp (mem_filter.mp h).1).2
      q hq (hd.trans (Nat.div_dvd_of_dvd (mem_filter.mp h).2)))
  have hw : p*(U/p-L/p) ≤ 3*N := by
    rw [Nat.mul_sub]
    apply Nat.sub_le_iff_le_add.mpr
    have hx := Nat.mul_div_le U p
    have hy := Nat.div_add_mod L p
    have hr := Nat.mod_lt L hp
    unfold U at hx ⊢
    unfold L at hy hr ⊢
    linarith only [hx,hy,hr,hpos]
  have hs := strip_card hl hin hm hd
  apply le_of_mul_le_mul_left _ (show 0 < k+2 by positivity)
  change (k+2)*((k+2)*p*S.card) ≤ _
  linarith only [Nat.mul_le_mul_left p hs,Nat.mul_le_mul_left (k+2) hw,
    hscale,Nat.mul_le_mul_right N hk]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
