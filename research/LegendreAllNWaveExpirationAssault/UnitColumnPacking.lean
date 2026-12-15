import ColumnSupport
import ChargedColumns
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

def unitColumns (W N : ℕ) := (range N).filter (fun j => (j+1).Coprime W)

def earlyProduction (D : ℕ) := ∑ i ∈ range D, D/(i+1)

theorem early_lower (k : ℕ) :
    (k+2)*2^k ≤ 2*earlyProduction (2^k) := by
  induction k with
  | zero => norm_num [earlyProduction]
  | succ k ih =>
    have ha : 2 * earlyProduction (2^k) ≤ ∑ i ∈ range (2^k), 2^(k+1)/(i+1) := by
      rw [earlyProduction,mul_sum]
      refine sum_le_sum fun i _ => (Nat.le_div_iff_mul_le (Nat.succ_pos i)).mpr ?_
      rw [pow_succ',mul_assoc]
      exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
    have hb : 2^k ≤ ∑ i ∈ range (2^k), 2^(k+1)/(2^k+i+1) := by
      refine le_trans (b := ∑ _i ∈ range (2^k), (1:ℕ)) (by simp) ?_
      refine sum_le_sum fun i hi => (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
      rw [pow_succ]
      linarith [mem_range.mp hi]
    have h : earlyProduction (2^(k+1)) = (∑ i ∈ range (2^k), 2^(k+1)/(i+1)) +
        ∑ i ∈ range (2^k), 2^(k+1)/(2^k+i+1) := by
      unfold earlyProduction
      conv_lhs => arg 1; rw [pow_succ,mul_two]
      rw [sum_range_add]
    rw [h]
    conv_lhs => rw [pow_succ]
    linarith only [ih,ha,hb]

theorem inflation_unique {W D a b j k : ℕ}
    (hb : ∀ p : ℕ, p.Prime → p ≤ D → p ∣ W)
    (ha : 0 < a) (hb' : 0 < b) (h1 : a ≤ D) (h2 : b ≤ D)
    (hj : j.Coprime W) (hk : k.Coprime W) (eq : a*j = b*k) : a = b ∧ j = k := by
  have h (d r : ℕ) (hd : 0 < d) (hle : d ≤ D) (hr : r.Coprime W) : d.Coprime r := by
    refine Nat.coprime_of_dvd' (fun p hp hpd hpr => ?_)
    have he := Nat.dvd_gcd hpr (hb p hp ((Nat.le_of_dvd hd hpd).trans hle))
    rwa [hr.gcd_eq_one] at he
  have hab : a = b := Nat.dvd_antisymm
    ((h a k ha h1 hk).dvd_of_dvd_mul_right (eq ▸ dvd_mul_right a j : a ∣ b*k))
    ((h b j hb' h2 hj).dvd_of_dvd_mul_right (eq.symm ▸ dvd_mul_right b k : b ∣ a*j))
  subst b
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left ha eq⟩

def pairIndex (s : ℕ × ℕ) := (s.1+1)*(s.2+1)-1

theorem packed_injection {W D N : ℕ} (hb : ∀ p : ℕ, p.Prime → p ≤ D → p ∣ W) :
    Set.InjOn pairIndex (↑(range D ×ˢ unitColumns W N)) := by
  rintro ⟨a,j⟩ hx ⟨b,k⟩ hy eq
  obtain ⟨ha,hj⟩ := mem_product.mp hx
  obtain ⟨hb',hk⟩ := mem_product.mp hy
  simp only [pairIndex] at eq
  have he : (a+1)*(j+1)=(b+1)*(k+1) := by
    have e := congrArg (·+1) eq
    rwa [Nat.sub_add_cancel (by exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)),
      Nat.sub_add_cancel (by exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))] at e
  obtain ⟨h,h'⟩ := inflation_unique hb (Nat.succ_pos _) (Nat.succ_pos _)
    (mem_range.mp ha) (mem_range.mp hb') (mem_filter.mp hj).2 (mem_filter.mp hk).2 he
  exact Prod.ext (Nat.succ.inj h) (Nat.succ.inj h')

theorem packed_same_column {D N j i : ℕ} (hj : j < N) :
    D/(i+1)*(markedColumn (N*N) (2*N) (j+1)).card ≤
    (3*N*D)/(pairIndex (i,j)+1) := by
  have h : (markedColumn (N*N) (2*N) (j+1)).card * (j+1) ≤ 3*N := by
    have he := Nat.mul_le_mul_right (j+1) (marked_count (Nat.succ_pos j) (N*N) (2*N))
    rw [Nat.add_mul (2*N/(j+1)) 1] at he
    linarith only [hj,he,Nat.div_mul_le_self (2*N) (j+1)]
  simp only [pairIndex,Nat.sub_add_cancel (by exact Nat.mul_pos (Nat.succ_pos i) (Nat.succ_pos j))]
  rw [Nat.le_div_iff_mul_le (by positivity)]
  linarith only [Nat.mul_le_mul (Nat.div_mul_le_self D (i+1)) h]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
