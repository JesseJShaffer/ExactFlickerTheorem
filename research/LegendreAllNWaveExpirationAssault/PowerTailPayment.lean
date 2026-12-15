import VerticalPowerTail
import OwnerPairs
import EarlierRankSigns
import EarlierLabelCells
import RulerTransfer
import OwnerPrice
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

def latePowers (N z r : ℕ) :=
  (ownerPairs N).filter fun v =>
    ∃ q ∈ Ioc z N, q.Prime ∧ q^(r+1) ∣ v.2+1

theorem latePowers_count {N z r : ℕ} (hz : 0 < z) :
    r*z^r*(latePowers N z r).card ≤ 3*N := by
  have hi : Set.InjOn pairAddress (latePowers N z r) := (paid_address_unique N).mono
    (fun _ h => (mem_filter.mp h).1)
  have hs : (latePowers N z r).image pairAddress ⊆ ownerPowerTail N z r := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨hm,q,hq,_,he⟩ := mem_filter.mp hv
    obtain ⟨_,_,_,hu,ha,hb⟩ := paid_pair_spec hm
    exact ownerPowerTail_contains (Nat.succ_pos _) hu ha hb (mem_Ioc.mp hq).1 he
  rw [←card_image_of_injOn hi]
  exact (Nat.mul_le_mul_left _ (card_le_card hs)).trans (ownerPowerTail_bound hz)

theorem correction_magnitude {j W : ℕ} (hw : 30 ∣ W) (hj : 2 ≤ j) :
    |earlierCorrection W j| ≤ (W:ℤ) := by
  have hu : (W.totient:ℤ) ≤ W := by exact_mod_cast Nat.totient_le W
  rw [earlier_rank_signs hw hj,abs_le]
  split_ifs <;> constructor <;> linarith

theorem paid_magnitude {N W : ℕ} {v : ℕ × ℕ} {a : ℕ → ℤ} (hn : 2 ≤ N)
    (hw : |a (v.2+1)| ≤ (W:ℤ)) (hv : v ∈ ownerPairs N) :
    |paidPair N a v| ≤
      (40*((Nat.log 2 N:ℤ)+1))*((N/3:ℕ)*W) := by
  have h1 : (ownerPrice v.1:ℤ) ≤ 40*((Nat.log 2 N:ℤ)+1) := by
    have hl := (paid_pair_spec hv).2.2.2.2.2
    have ht : v.1 ≤ N^2 := by
      rw [pairAddress] at hl
      linarith only [hl,Nat.mul_le_mul_left v.1 (paid_pair_spec hv).2.2.1,
        Nat.mul_le_mul_left N hn]
    have hh := Nat.log_mono_right (b := 2) (Nat.pow_le_pow_left ht 20)
    have he := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
    have hc : N^(2*20) ≤ 2^((Nat.log 2 N+1)*(2*20)) := by
      rw [pow_mul (2:ℕ) (Nat.log 2 N+1)]
      exact Nat.pow_le_pow_left he.le _
    rw [←pow_mul] at hh
    have hm := hh.trans (Nat.log_mono_right hc)
    rw [Nat.log_pow (by norm_num : 1 < 2)] at hm
    unfold ownerPrice
    linarith
  have h2 : heldTime N v.1 v.2 ≤ N/3 := by
    rw [heldTime]
    exact (card_filter_le _ _).trans (card_range _).le
  rw [paidPair,abs_mul,abs_mul,Int.abs_natCast,Int.abs_natCast]
  exact mul_le_mul h1 (mul_le_mul (Int.ofNat_le.mpr h2)
    hw (abs_nonneg _) (by positivity))
    (by positivity) (by positivity)

theorem power_tail_abs {N z r W : ℕ} {a : ℕ → ℤ} (hn : 2 ≤ N)
    (hw : ∀ j, 2 ≤ j → |a j| ≤ (W:ℤ)) (hz : 0 < z) :
    ((r*z^r:ℕ):ℤ)*∑ v ∈ latePowers N z r, |paidPair N a v| ≤
    120*((Nat.log 2 N:ℤ)+1)*N*↑(N/3)*W := by
  have h := latePowers_count (N := N) (r := r) hz
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s := latePowers N z r) (fun v hv => paid_magnitude hn
    (hw _ (paid_pair_spec (mem_filter.mp hv).1).2.2.1) (mem_filter.mp hv).1)) (Int.natCast_nonneg _)).trans
  rw [sum_const,nsmul_eq_mul]
  exact_mod_cast (show r*z^r*((latePowers N z r).card*(40*(Nat.log 2 N+1)*(N/3*W))) ≤
      120*(Nat.log 2 N+1)*N*(N/3)*W by
    linarith only [Nat.mul_le_mul_right ((Nat.log 2 N+1)*(N/3)*W) h])
theorem power_tail_payment {N z r W : ℕ} (hn : 2 ≤ N) (hw : 30 ∣ W) (hz : 0 < z) :
    ((r*z^r:ℕ):ℤ)*∑ v ∈ latePowers N z r, |paidPair N (earlierCorrection W) v| ≤
    120*((Nat.log 2 N:ℤ)+1)*N*↑(N/3)*W :=
  power_tail_abs hn (fun _ hj => correction_magnitude hw hj) hz

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
