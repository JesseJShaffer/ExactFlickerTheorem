import FactorialBand
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
variable {c N R j t m : ℕ}

theorem return_packet_prod (hN : c + R = N) (hs : R ≤ c)
    (B : Finset ℕ) (hB : B ⊆ gapPrimes c N) :
    (∏ p ∈ B, p) ∣ N.choose R := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert p B hp ih =>
    obtain ⟨hi,hq⟩ := mem_filter.mp (hB (mem_insert_self p B))
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    have hb := (insert_subset_iff.mp hB).2
    rw [prod_insert hp]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ ?_ (ih hb)
    · exact Nat.coprime_prod_right_iff.mpr fun q hm =>
        (Nat.coprime_primes hq (mem_filter.mp (hb hm)).2).mpr
          (fun h => hp (h.symm ▸ hm))
    have hm := Nat.dvd_factorial hq.pos hu
    rw [←Nat.choose_mul_factorial_mul_factorial (show R ≤ N by linarith)] at hm
    exact (prime_leaves_packet hq (hs.trans_lt hl)).dvd_of_dvd_mul_right
      ((prime_leaves_packet hq (show N-R < p by rw [←hN,Nat.add_sub_cancel]; exact hl)
        ).dvd_of_dvd_mul_right hm)

theorem rung_fraction (h : t ≤ m) :
    (m+1)^t*(m+1-t) ≤ (m+1)*m^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht0 : t ≤ m := Nat.le_of_succ_le h
    rw [pow_succ,pow_succ]
    have h1 : (m+1)*(m+1-(t+1)) ≤ m*(m+1-t) := by
      rw [Nat.succ_sub_succ_eq_sub,show m+1-t=m-t+1 from by
        linarith [Nat.sub_add_cancel ht0,Nat.sub_add_cancel (Nat.le_succ_of_le ht0)]]
      nlinarith only [Nat.sub_le m t]
    calc
      _ ≤ (m+1)^t * (m*(m+1-t)) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ h1
      _ = (m+1)^t*(m+1-t)*m := by ring
      _ ≤ (m+1)*m^t*m := Nat.mul_le_mul_right _ (ih ht0)
      _ = _ := by ring

theorem ruler_choose_envelope (hR : R ≤ N) (hN : N ≤ t*R)
    (hm : 0 < m) (ht : 2*t ≤ m) : N.choose R ≤ (2*m)^R := by
  have hb : (m+1)^t ≤ 2*m^t := by
    have ht0 : t ≤ m := by linarith
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos m)
    calc
      _ ≤ (m+1)^t*(2*(m+1-t)) :=
        Nat.mul_le_mul_left _ (by linarith [Nat.sub_add_cancel (Nat.le_succ_of_le ht0)])
      _ = 2*((m+1)^t*(m+1-t)) := by ring
      _ ≤ 2*((m+1)*m^t) := Nat.mul_le_mul_left _ (rung_fraction ht0)
      _ = _ := by rw [Nat.succ_eq_add_one]; ring
  have hc : m^(N-R)*N.choose R ≤ (m+1)^N := by
    rw [add_comm,add_pow]
    simpa only [one_pow,one_mul,Nat.cast_id] using
      (single_le_sum (s:=range (N+1)) (f:=fun i => (1:ℕ)^i*m^(N-i)*(N.choose i))
        (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hR)))
  have hs : (m+1)^N ≤ 2^R*m^N := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < m^(t*R-N) by positivity)
    calc
      _ ≤ (m+1)^(t*R-N)*(m+1)^N :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ m) _)
      _ = ((m+1)^t)^R := by rw [Nat.pow_sub_mul_pow _ hN,pow_mul]
      _ ≤ (2*m^t)^R := Nat.pow_le_pow_left hb _
      _ = _ := by rw [mul_pow,←pow_mul,mul_left_comm _ (2^R),Nat.pow_sub_mul_pow _ hN]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m^(N-R) by positivity)
  rw [mul_pow,mul_left_comm _ (2^R),Nat.pow_sub_mul_pow _ hR]
  exact hc.trans hs

theorem return_rung_price {k : ℕ} (hN : c+R=N) (hs : R ≤ c) (ht : N ≤ 2^j*R)
    (hk : 2^k ≤ c+1) :
    k*(gapPrimes c N).card ≤ (j+2)*R := by
  let B := gapPrimes c N
  have hR : R ≤ N := by linarith
  apply (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp
  rw [pow_mul,pow_mul,show 2^(j+2)=2*(2*2^j) by ring]
  calc
    _ ≤ (c+1)^B.card := Nat.pow_le_pow_left hk _
    _ = ∏ _p ∈ B, (c+1) := (prod_const _).symm
    _ ≤ ∏ p ∈ B, p := prod_le_prod (f:=fun _ => c+1) (g:=fun i => i) (fun p (hp : p ∈ B) => show c+1 ≤ p from (mem_Ioc.mp (mem_filter.mp hp).1).1)
    _ ≤ N.choose R := Nat.le_of_dvd (Nat.choose_pos hR)
      (return_packet_prod hN hs B (Subset.refl _))
    _ ≤ _ := ruler_choose_envelope hR ht (by positivity) le_rfl


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
