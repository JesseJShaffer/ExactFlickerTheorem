import ExactCarryArea
import ChargedColumns
import ColumnSupport
import RationalRulerReturn
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

/-- A translation along the same physical cofactor grid. The overhang has
length u at each edge even when the translated interval is disjoint. -/
theorem paired_crest_transport {W B m u : ℕ} {c F G : ℕ → ℤ} {C M D : ℤ}
    (hw : ∀ i, c (i+W) = c i) (hu : u = W*m+1)
    (hc : ∀ i, |c i| ≤ C) (hf : ∀ i, |F i| ≤ M)
    (hd : ∀ i < B, |F i-G i| ≤ D) :
    |(∑ i ∈ range B, (c (i+1)-c i)*F i) -
      ∑ i ∈ range B, c (i+u)*(G i-F (i+u))| ≤ C*((B:ℤ)*D+2*u*M) := by
  let f := fun i => c i * F i
  have hh (a : ℕ) : |∑ i ∈ range u, f (a+i)| ≤ (u:ℤ)*(C*M) := by
    apply (abs_sum_le_sum_abs _ _).trans
    rw [show (u:ℤ)*(C*M) = ∑ _ ∈ range u, C*M by simp]
    refine sum_le_sum fun i _ => ?_
    rw [show f (a+i) = c (a+i)*F (a+i) from rfl,abs_mul]
    exact mul_le_mul (hc _) (hf _) (abs_nonneg _) ((abs_nonneg _).trans (hc 0))
  have h0 : |∑ i ∈ range u, f i| ≤ (u:ℤ)*(C*M) := by simpa using hh 0
  have ha : |∑ i ∈ range B, c (i+u)*(F i-G i)| ≤ (B:ℤ)*(C*D) := by
    apply (abs_sum_le_sum_abs _ _).trans
    rw [show (B:ℤ)*(C*D) = ∑ _ ∈ range B, C*D by simp]
    refine sum_le_sum fun i hi => ?_
    rw [abs_mul]
    exact mul_le_mul (hc _) (hd i (mem_range.mp hi)) (abs_nonneg _) ((abs_nonneg _).trans (hc 0))
  have hs : (∑ i ∈ range B, f (i+u)) + ∑ i ∈ range u, f i =
      (∑ i ∈ range B, f i) + ∑ i ∈ range u, f (B+i) := by
    simp_rw [add_comm _ u]
    rw [add_comm,←sum_range_add,←sum_range_add,add_comm u B]
  have he : (∑ i ∈ range B, (c (i+1)-c i)*F i) =
      (∑ i ∈ range B, c (i+u)*(F i-F (i+u)))+
      (∑ i ∈ range u, f (B+i)) - ∑ i ∈ range u, f i := by
    have hx (i : ℕ) : c (i+1) = c (i+u) := by rw [hu,return_slot hw]
    have hy : (∑ i ∈ range B, c (i+u)*(F i-F (i+u))) =
        (∑ i ∈ range B, c (i+1)*F i)-∑ i ∈ range B, f (i+u) := by
      simp only [hx,mul_sub,f,sum_sub_distrib]
    rw [hy]
    simp only [sub_mul,sum_sub_distrib]
    unfold f at *
    linarith only [hs]
  have hv : (∑ i ∈ range B, c (i+u)*(F i-F (i+u))) =
      (∑ i ∈ range B, c (i+u)*(F i-G i)) + ∑ i ∈ range B, c (i+u)*(G i-F (i+u)) := by
    rw [←sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [he,hv,abs_le]
  constructor <;> linarith only [abs_le.mp ha,abs_le.mp h0,abs_le.mp (hh B)]

theorem paired_crest_shift {W B m u : ℕ} {c F : ℕ → ℤ} {C M D : ℤ}
    (hw : ∀ i, c (i+W) = c i) (hu : u = W*m+1)
    (hc : ∀ i, |c i| ≤ C) (hf : ∀ i, |F i| ≤ M)
    (hd : ∀ i < B, |F i-F (i+u)| ≤ D) :
    |∑ i ∈ range B, (c (i+1)-c i)*F i| ≤ C*((B:ℤ)*D+2*u*M) := by
  simpa only [sub_self,mul_zero,sum_const_zero,sub_zero] using
    paired_crest_transport (G := fun i => F (i+u)) hw hu hc hf hd

def rimArea (N j : ℕ) : ℤ := phaseArea (N*N) (2*N-N/3) (N/3) j

theorem rimArea_bound {N T j : ℕ} (hj : 0 < j) (ht : 0 < T) (hh : N ≤ T*j) :
    |rimArea N j| ≤ (N:ℤ)*T := by
  have h1 : (2*N-N/3)/j ≤ 2*T := by
    apply Nat.le_of_mul_le_mul_right _ hj
    linarith only [hh,(Nat.div_mul_le_self (2*N-N/3) j).trans (Nat.sub_le _ _)]
  have hs : phaseArea (N*N) (2*N-N/3) (N/3) j ≤ (N/3)*(2*T+1) := by
    rw [←marked_area hj]
    have hv : (N/3)*(2*T+1) = ∑ _ ∈ range (N/3), (2*T+1) := by simp
    rw [hv]
    exact sum_le_sum fun i _ => (marked_count hj _ _).trans (Nat.add_le_add_right h1 _)
  have hb : phaseArea (N*N) (2*N-N/3) (N/3) j ≤ N*T := hs.trans (le_trans
    (Nat.mul_le_mul_left _ (show 2*T+1 ≤ 3*T by linarith))
    (by linarith only [Nat.mul_le_mul_right T (Nat.mul_div_le N 3)]))
  rw [rimArea,Int.abs_natCast]
  exact_mod_cast hb

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
