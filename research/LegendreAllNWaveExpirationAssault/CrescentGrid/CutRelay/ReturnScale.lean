import ReturnPrice
import ReturnRungs
import CutPrice

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar
variable {N b c k j : ℕ}

theorem return_fourth (hk : 16 ≤ k) : k^4 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h : 16*(k+1) ≤ 17*k := by linarith
    have hp := Nat.pow_le_pow_left h 4
    rw [mul_pow,mul_pow] at hp
    rw [pow_succ 2 k]
    change (k+1)^4 ≤ _
    linarith only [hp,ih,Nat.zero_le (k^4)]

def outerCut (N k : ℕ) := N-(N/k+1)

theorem return_scale (hk : 16 ≤ k) (ht : k ≤ 2^j) (hl : 2^(k+1) ≤ N) (hb : 2 ≤ b) :
    k^2 * laterCount N b (outerCut N k) ≤ (j+2)*(N+k)+2*N := by
  let R := N/k+1
  let c := outerCut N k
  have h4 : k^4 ≤ N := (return_fourth hk).trans
    ((Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_succ k)).trans hl)
  have h8 : 8*k ≤ N := by
    have hj := Nat.pow_le_pow_left hk 3
    nlinarith only [h4,Nat.mul_le_mul_left k hj,Nat.zero_le k]
  have hv : k*R ≤ N+k := by
    dsimp [R]; rw [mul_add,mul_one,mul_comm k]; exact Nat.add_le_add_right (Nat.div_mul_le_self N k) _
  have hr : 4*R ≤ N := by linarith only [h8,hv,Nat.mul_le_mul_right R hk,Nat.zero_le N]
  have he : c+R=N := Nat.sub_add_cancel (by linarith : R ≤ N)
  have hs : R ≤ c := by linarith
  have hc : 1 ≤ c := by linarith
  have hN : N ≤ 2^j*R := by
    refine le_trans ?_ (Nat.mul_le_mul_right R ht)
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by linarith : 0 < k)).mp (Nat.lt_succ_self (N/k)) |>.le
  have hc1 : 2^k ≤ c+1 := by rw [pow_succ] at hl; linarith only [he,hs,hl]
  have hp : k^2 * Nat.sqrt N ≤ N := by
    have hg : k^2 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by rw [←pow_add]; exact h4)
    exact (Nat.mul_le_mul_right _ hg).trans (Nat.sqrt_le N)
  have hd : k^2 * returnRoom N c ≤ N := by
    have hu : returnRoom N c * (2*(c+1)) ≤ R^2 := by
      refine (Nat.div_mul_le_self ((N-c)^2-1) (2*(c+1))).trans ?_
      rw [show N-c=R from Nat.sub_eq_of_eq_add' he.symm]
      exact Nat.sub_le _ _
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2*(c+1))
    calc
      _ = k^2*(returnRoom N c * (2*(c+1))) := mul_assoc ..
      _ ≤ k^2 * R^2 := Nat.mul_le_mul_left _ hu
      _ = (k*R)^2 := (mul_pow _ _ _).symm
      _ ≤ (N+k)^2 := Nat.pow_le_pow_left hv _
      _ ≤ _ := by
        have hg : 3*N ≤ 4*c := by linarith
        nlinarith only [Nat.pow_le_pow_left (show 8*(N+k) ≤ 9*N by linarith) 2,
          Nat.mul_le_mul_left N hg,Nat.zero_le N,sq_nonneg N]
  have hh := Nat.mul_le_mul_left k (return_rungs hb hc he hs hN hc1)
  nlinarith only [hh, Nat.mul_le_mul_left (j+2) hv, hp, hd]

theorem cut_count_interval (hk : 16 ≤ k) (ht : k ≤ 2^j) (hl : 2^(k+1) ≤ N)
    (hb : 2 ≤ b) (htop : b ≤ N) :
    let P := ((shellSet N).filter Nat.Prime).card
    let K := cutCount N b (outerCut N k)
    P ≤ K ∧ k^2*K ≤ k^2*P + ((j+2)*(N+k)+2*N) := by
  let c := outerCut N k
  have h1 : 1 ≤ b := by linarith
  have hn := h1.trans htop
  have le := cut_prime_floor (c:=c) hn h1 htop
  have hp := cut_prime_sum hn h1 htop
  have hv : (((shellSet N).filter Nat.Prime).card : ℤ) ≤ cutCount N b c := by
    rw [←hp,cutCount,Nat.cast_sum]
    refine sum_le_sum fun x hx => ?_
    have ht := (mem_filter.mp (mem_sdiff.mp hx).1).1
    rw [cut_bits_exact ht (shell_bounds ht).1]
    split <;> simp
  rw [cut_total_sub] at le
  dsimp only
  refine ⟨by exact_mod_cast hv,?_⟩
  have ha : cutCount N b c ≤ ((shellSet N).filter Nat.Prime).card + laterCount N b c := by
    exact_mod_cast (sub_le_iff_le_add.mp le)
  have hx := Nat.mul_le_mul_left (k^2) ha
  rw [mul_add] at hx
  exact hx.trans (Nat.add_le_add_left (return_scale hk ht hl hb) _)


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
