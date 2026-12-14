module

public import RepeatGeometricPrice

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def repScope (J a x : ℕ) : Prop :=
  repClass J a x ∨ repLarge (2^(2*x.primeFactors.card+17)) x

instance repScopeTest (J a x : ℕ) : Decidable (repScope J a x) := by
  unfold repScope
  infer_instance

def repCharge (N J a x : ℕ) : ℚ :=
  if repScope J a x then max (taperedDebit N N.factorial x) 0 else 0

theorem rep_flex_covers {N x : ℕ} (hn : 0 < N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (hf : repLarge (2^(2*x.primeFactors.card+17)) x) :
    |taperedDebit N N.factorial x| ≤ (↑N.factorial:ℚ)*N*repFlex N x := by
  rw [repFlex,repHeight,ite_eq_left hf]
  exact rep_row_price hn hl hu le_rfl

theorem rep_flex_union {N J a x : ℕ} (hn : 0 < N) (ha : 2*J+17 ≤ a)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) :
    repCharge N J a x ≤ (↑N.factorial:ℚ)*N * (repBase J a x + repFlex N x) := by
  have hb : 0 ≤ repBase J a x := by unfold repBase; split <;> positivity
  have hh := rep_flex_nonneg N x
  have hz : (0:ℚ) ≤ ↑N.factorial*N := by positivity
  unfold repCharge
  split
  · rename_i h
    apply max_le _ (by positivity)
    by_cases hf : repLarge (2^(2*x.primeFactors.card+17)) x
    · exact ((le_abs_self _).trans (rep_flex_covers hn hl hu hf)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hb) hz)
    have hc := h.resolve_right hf
    have ht : ¬repLarge (2^a) x := by
      rintro ⟨p,hp,hq,hd⟩
      have hs : 2*x.primeFactors.card+17 ≤ a := by linarith only [ha,hc.1]
      exact hf ⟨p,hp,(Nat.pow_le_pow_right (by norm_num) hs).trans_lt hq,hd⟩
    have he := rep_rank_price (J:=J) hn (show 1 ≤ a by linarith) hl hu
    rw [repPay,ite_eq_left hc,repHeight,ite_eq_right ht,mul_zero,add_zero] at he
    exact ((le_max_left _ _).trans he).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right hh) hz)
  positivity

theorem rep_union_clip {N J a i : ℕ} (hn : 5757600 ≤ Nat.log 2 N)
    (ha : 2*J+17 ≤ a) (hs : 2^(5*slotOctave J (1600*a)) ≤ N)
    (hi : i ∈ Finset.range N) :
    100*(∑ j ∈ Finset.range N,repCharge N J a (N*N+i+j+1)) ≤ (↑N.factorial:ℚ)*N*N := by
  have hp := lt_of_lt_of_le (by positivity) hs
  have he := Finset.sum_le_sum (s:=Finset.range N) (fun j hj =>
    rep_flex_union hp ha (tapered_frame_address hi hj).1 (tapered_frame_address hi hj).2)
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at he
  have hc : 200*(∑ j ∈ Finset.range N,repFlex N (N*N+i+j+1)) ≤ N := by
    rw [slot_rank_translate]
    have hsub : Finset.Ioc (N*N+i) (N*N+i+N) ⊆ repShell N := by
      intro x hx
      have h := Finset.mem_Ioc.mp hx
      exact Finset.mem_Ioc.mpr ⟨(Nat.le_add_right _ _).trans_lt h.1,
        h.2.trans (by linarith [Finset.mem_range.mp hi])⟩
    exact (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => rep_flex_nonneg N _))
      (by norm_num : (0:ℚ) ≤ 200)).trans (rep_flex_total hn)
  have hz : (0:ℚ) ≤ ↑N.factorial*N := by positivity
  linarith only [he,mul_le_mul_of_nonneg_left hc hz,
    mul_le_mul_of_nonneg_left (rep_base_clip hs (N*N+i)) hz]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
