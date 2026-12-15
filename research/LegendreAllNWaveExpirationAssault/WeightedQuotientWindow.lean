import PairedAreaTransport
import ChargedColumns
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

def labelTotal (f : ℕ → ℤ) (x : ℕ) := ∑ p ∈ range x, f (p+1)

theorem label_interval (f : ℕ → ℤ) {a b : ℕ} (h : a ≤ b) :
    (∑ p ∈ Ioc a b, f p) = labelTotal f b - labelTotal f a := by
  have he : Ioc a b = Ico (a+1) (b+1) := by
    ext p
    simp only [mem_Ioc,mem_Ico,Nat.lt_succ_iff,Nat.succ_le_iff]
  rw [he,←sum_Ico_add',sum_Ico_eq_sub _ h]
  rfl

theorem label_lift (f : ℕ → ℤ) (d x : ℕ) :
    labelTotal (fun p => f (p+d)) x = labelTotal f (x+d)-labelTotal f d := by
  rw [add_comm x d,labelTotal,labelTotal,labelTotal,sum_range_add,add_sub_cancel_left]
  exact sum_congr rfl fun p _ => by congr 1; ring

theorem label_lipschitz {f : ℕ → ℤ} {C : ℕ} (hc : ∀ p, |f p| ≤ (C:ℤ)) (a b : ℕ) :
    |labelTotal f a-labelTotal f b| ≤ C*|(a:ℤ)-b| := by
  wlog h : b ≤ a generalizing a b
  · rw [abs_sub_comm,abs_sub_comm (a:ℤ)]
    exact this b a (le_of_not_ge h)
  rw [←label_interval f h,abs_of_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr h))]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun p _ => hc p).trans
  rw [sum_const,Nat.card_Ioc,nsmul_eq_mul,Int.ofNat_sub h,mul_comm]

def labelWindow (f : ℕ → ℤ) (a m j : ℕ) :=
  ∑ s ∈ range m, labelTotal f ((a+s)/j)

def paidArea (f : ℕ → ℤ) (a H m j : ℕ) :=
  ∑ s ∈ range m, ∑ p ∈ markedColumn (a+s) H j, f p

theorem paid_by_windows (f : ℕ → ℤ) (a H m j : ℕ) :
    paidArea f a H m j = labelWindow f (a+H) m j-labelWindow f a m j := by
  rw [labelWindow,labelWindow,←sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [markedColumn,label_interval _ (Nat.div_le_div_right (Nat.le_add_right _ H)),add_right_comm a s H]

theorem one_price_gap {j u d D x C : ℕ} {f : ℕ → ℤ} (hc : ∀ p, |f p| ≤ (C:ℤ))
    (hj : 0 < j)
    (hh : x*u ≤ d*(j*(j+u)) + D*j ∧ d*(j*(j+u)) ≤ x*u + D*j) :
    |labelTotal f (x/j)-labelTotal f (x/(j+u)+d)| ≤
    C*((↑((x+D)/j):ℤ)-↑(x/j)+(↑((x+D)/(j+u))-↑(x/(j+u)))) := by
  have ha := floor_transport hj hh
  apply (label_lipschitz hc _ _).trans
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg C)
  have h1 := Int.ofNat_le.mpr ha.1
  have h2 := Int.ofNat_le.mpr ha.2
  rw [Nat.cast_add] at h1 h2 ⊢
  have hb (b : ℕ) : (↑(x/b):ℤ) ≤ ↑((x+D)/b) :=
    Int.ofNat_le.mpr (Nat.div_le_div_right (Nat.le_add_right x D))
  rw [abs_le]
  constructor <;> linarith only [h1,h2,hb j,hb (j+u)]

theorem one_window_gap {a j u d m D C : ℕ} {f : ℕ → ℤ}
    (hc : ∀ p, |f p| ≤ (C:ℤ)) (hj : 0 < j)
    (hh : ∀ s < m, (a+s)*u ≤ d*(j*(j+u))+D*j ∧ d*(j*(j+u)) ≤ (a+s)*u+D*j) :
    |labelWindow f a m j - (labelWindow (fun p => f (p+d)) a m (j+u) + m*labelTotal f d)| ≤
      C*(2*(D:ℤ)*(↑(m/j)+1)) := by
  have h0 (k : ℕ) (hk : j ≤ k) :
      (∑ s ∈ range m, ((↑((a+s+D)/k):ℤ)-↑((a+s)/k))) ≤ (D:ℤ)*(↑(m/j)+1) := by
    have hb := (quotient_window_shift (hj.trans_le hk) a m D).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left D (Nat.add_le_add_right
        (show m/k ≤ m/j from Nat.div_le_div_left hk hj) 1)) _)
    have hv := Int.ofNat_le.mpr hb
    rw [sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum]
    simp_rw [add_right_comm a _ D]
    unfold quotientWindow windowSum at hv
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hv
    linarith only [hv]
  have hl : labelWindow (fun p => f (p+d)) a m (j+u) + m*labelTotal f d =
      ∑ s ∈ range m, labelTotal f ((a+s)/(j+u)+d) := by
    simp only [labelWindow,label_lift,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
      sub_add_cancel]
  rw [hl,labelWindow,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun s hs => one_price_gap hc hj (hh s (mem_range.mp hs)))).trans
  rw [←mul_sum,sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
  linarith only [h0 j le_rfl,h0 (j+u) (Nat.le_add_right j u)]

theorem paid_area_transfer {a H j u d m D C : ℕ} {f : ℕ → ℤ}
    (hc : ∀ p, |f p| ≤ (C:ℤ)) (hj : 0 < j)
    (hp : ∀ x, a ≤ x → x ≤ a+H+m →
      x*u ≤ d*(j*(j+u))+D*j ∧ d*(j*(j+u)) ≤ x*u+D*j) :
    |paidArea f a H m j - paidArea (fun p => f (p+d)) a H m (j+u)| ≤
      4*C*(D:ℤ)*(↑(m/j)+1) := by
  have ha := one_window_gap (m := m) (a := a) hc hj (fun s hs =>
    hp _ (by linarith) (by linarith))
  have hb := one_window_gap (m := m) (a := a+H) hc hj (fun s hs =>
    hp _ (by linarith) (by linarith))
  rw [paid_by_windows,paid_by_windows,abs_le]
  constructor <;> linarith only [abs_le.mp ha,abs_le.mp hb]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
