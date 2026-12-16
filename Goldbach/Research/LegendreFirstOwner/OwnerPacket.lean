import Goldbach.Research.LegendreFirstOwner.OwnerClip
import Goldbach.Research.LegendreFirstOwner.OwnerRung
import Goldbach.Research.LegendreFirstOwner.OwnerScale
import Goldbach.Research.LegendreFirstOwner.OwnerTelescope
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
variable {N b p x y k P L M a d j : ℕ}

def openCount (N b p L : ℕ) :=
  2 * ∑ x ∈ liveFiber N b p, (openReturns N b p L x).card

def openEnergy (N b P L : ℕ) : ℚ :=
  ∑ p ∈ gapPrimes b P, liveGauge N (liveCount N b) p * (p * (openCount N b p L:ℚ))

def sleeve (N b P L : ℕ) := P+2*(P*L+5*(N/b))

theorem forward_balance (S : Finset ℕ) :
    S.card^2 = S.card + 2*∑ x ∈ S, (S.filter (x<·)).card := by
  have ht (x y : ℕ) :
      1 = (if x=y then 1 else 0)+(if x<y then 1 else 0)+(if y<x then 1 else 0) := by
    rcases lt_trichotomy x y with h|h|h
    · simp [h,h.ne,not_lt.mpr h.le]
    · simp [h]
    simp [h,h.ne',not_lt.mpr h.le]
  have hs : S.card^2 = ∑ x ∈ S, ∑ y ∈ S,
      ((if x=y then 1 else 0)+(if x<y then 1 else 0)+(if y<x then 1 else 0)) := by
    simp only [←ht,sum_const,nsmul_eq_mul,mul_one,sq,Nat.cast_id]
  have hd : (∑ x ∈ S, ∑ y ∈ S, if x=y then 1 else 0) = S.card := by
    calc
      _ = ∑ _x ∈ S, 1 := sum_congr rfl fun x h => by simp [h]
      _ = _ := by simp
  rw [hs]
  simp only [sum_add_distrib,hd,card_filter]
  rw [sum_comm (f:=fun x y : ℕ => if y<x then 1 else 0)]
  ring

theorem open_column (hb : 2 ≤ b) (hn : N < (b+1)^3) (hp : p ∈ gapPrimes b N)
    (hu : p ≤ P) (L : ℕ) :
    p*(liveFiber N b p).card^2 ≤ p*openCount N b p L +
      sleeve N b P L * (liveFiber N b p).card := by
  let S := liveFiber N b p
  have he (x : ℕ) (h : x ∈ S) : p*(S.filter (x<·)).card ≤
      p*(openReturns N b p L x).card + (P*L+5*(N/b)) := by
    refine (Nat.mul_le_mul_left _ ((card_le_card (live_forward_cover hb hn hp h L)).trans
      (card_union_le ..))).trans ?_
    rw [mul_add]
    exact Nat.add_le_add_left ((folded_price hb hn hp h L).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hu) _)) _
  have h := sum_le_sum he
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_const,nsmul_eq_mul] at h
  rw [forward_balance,openCount,sleeve]
  unfold S at h
  linarith only [h,Nat.mul_le_mul_right (liveFiber N b p).card hu]

theorem open_energy_bound (hb : 2 ≤ b) (hn : N < (b+1)^3)
    (hm : 0 < liveCount N b) (hl : b ≤ P) (hu : P ≤ N) (L : ℕ) :
    liveEnergy N b P ≤ openEnergy N b P L +
      (sleeve N b P L:ℚ) * (16384/(liveCount N b:ℚ)) := by
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (live_cost_sum hm hl hu) (Nat.cast_nonneg _)))
  rw [liveEnergy,openEnergy,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun p h => ?_
  obtain ⟨hi,hp⟩ := mem_filter.mp h
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hi
  have hx := open_column hb hn (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1,h2.trans hu⟩,hp⟩) h2 L
  have he : (p:ℚ)*(liveFiber N b p).card^2 ≤ p*(openCount N b p L:ℚ) +
      (sleeve N b P L:ℚ)*(liveFiber N b p).card := by exact_mod_cast hx
  have hg : 0 ≤ liveGauge N (liveCount N b) p := live_weight_nn ..
  linarith only [mul_le_mul_of_nonneg_left he hg]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
