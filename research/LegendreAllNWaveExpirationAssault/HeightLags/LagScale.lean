import HeightRungs
import HeightInterior
import SparseRungs
import LagPacket

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
variable {N b t p x y k P L : ℕ}

def lagStop (N : ℕ) := 2^(heightSpan N/2)

theorem lag_width_step {j : ℕ} (hj : 38≤j) :
    2*(j+40)*1000000000 ≤ 2^j := by
  induction j,hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ]
    linarith only [ih,hj]

theorem lag_width (hn : 1<N) (hs : heightStart N) :
    2*(sparseIndex N+40) ≤ heightSpan N := by
  have hh : 45 ≤ Nat.log 2 (Nat.log 2 N) :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two (Nat.log_pos Nat.one_lt_two hn).ne').mpr
      ((by norm_num : (2:ℕ)^45 ≤ 40000000000000).trans hs)
  exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 1000000000)).mpr
    (lag_width_step (Nat.le_sub_of_add_le hh))

theorem lag_stop_power (hn : 1<N) (hs : heightStart N) :
    N < lagStop N ^ 2000000000000 := by
  rw [lagStop,←pow_mul]
  refine (Nat.lt_pow_succ_log_self Nat.one_lt_two N).trans_le (Nat.pow_le_pow_right Nat.two_pos ?_)
  have hl := Nat.lt_mul_div_succ (heightSpan N) (by norm_num : 0 < 2)
  linarith only [hl,height_paid_span hn hs,lag_width hn hs,Nat.zero_le (sparseIndex N)]

theorem lag_width_budget (hn : 1<N) (hs : heightStart N) :
    lagStop N * 2^sparseIndex N * 2^40 ≤ 2^heightSpan N ∧ 2^heightSpan N ≤ N := by
  constructor
  · rw [lagStop,←pow_add,←pow_add]
    apply Nat.pow_le_pow_right Nat.two_pos
    linarith only [lag_width hn hs,Nat.div_mul_le_self (heightSpan N) 2]
  have h := Nat.pow_le_pow_right Nat.two_pos (show heightSpan N ≤ 2^sparseIndex N from
    Nat.div_le_self ..)
  exact h.trans (((Nat.pow_le_pow_left (by norm_num : 2≤4) _).trans
    (Nat.le_self_pow (by norm_num : 64 ≠ 0) _)).trans
      (sparse_bracket hn (height_fit hn hs).2.2).1)

theorem lag_clip_absorb {M : ℕ} (hn : 1<N) (hs : heightStart N)
    (hm : N ≤ 256000*2^sparseIndex N*M) :
    lagClipPrice (heightCut N (heightSpan N)) (lagStop N) ≤ (M:ℚ)/1000 := by
  obtain ⟨hu,hl⟩ := lag_width_budget hn hs
  let P := heightCut N (heightSpan N)
  let L := lagStop N
  let g := 2^sparseIndex N
  have hp : (P+1)*2^heightSpan N ≤ 3*N := by
    unfold P heightCut
    linarith only [Nat.div_mul_le_self N (2^heightSpan N),hl]
  have hi : 1 ≤ L := by unfold L lagStop; exact Nat.one_le_pow _ _ Nat.two_pos
  have h0 : 0 < L*g := Nat.mul_pos hi (by unfold g; positivity)
  have he : (108*L+54)*(P+1)*1000 ≤ M := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos h0 (show 0 < (2:ℕ)^40 by positivity))
    calc
      _ ≤ 162*L*(P+1)*1000*(L*g*2^40) := by gcongr; linarith only [hi]
      _ ≤ 162*L*1000*((P+1)*2^heightSpan N) := by
        rw [show 162*L*(P+1)*1000*(L*g*2^40)=162*L*1000*((P+1)*(L*g*2^40)) by ring]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu)
      _ ≤ 162*L*1000*(3*(256000*g*M)) := Nat.mul_le_mul_left _
        (hp.trans (Nat.mul_le_mul_left _ hm))
      _ ≤ M*(L*g*2^40) := by
        linarith only [Nat.zero_le (M*L*g)]
  rw [lagClipPrice,le_div_iff₀ (by norm_num)]
  exact_mod_cast he

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
