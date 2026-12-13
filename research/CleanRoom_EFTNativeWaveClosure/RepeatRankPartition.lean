module

public import RepeatPivotCharge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def repClass (J a x : ℕ) := x.primeFactors.card ≤ J ∧
  (slotLow J x ∨ x.minFac ≤ 2^a ∨ ¬ Squarefree x)

instance repClassTest (J a x : ℕ) : Decidable (repClass J a x) := by
  unfold repClass
  infer_instance

def repPay (N J a x : ℕ) : ℚ :=
  if repClass J a x then max (taperedDebit N N.factorial x) 0 else 0

def repBase (J a x : ℕ) : ℚ := if x.primeFactors.card ≤ J then (2:ℚ)^J*a else 0

theorem rep_height_price {N x a : ℕ} (hn : 0 < N) (hx : 0 < x)
    (hu : x.minFac ≤ 2^a ∨ ¬ Squarefree x) :
    slotCenter N x.minFac ≤ (a:ℚ)+repHeight N a x := by
  by_cases hl : x.minFac ≤ 2^a
  · exact ((slot_center_mono N hl).trans (slot_center_octave hn a)).trans
      (le_add_of_nonneg_right (rep_height_pos _ _ _))
  have h := hu.resolve_left hl
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨p,hp,hd⟩ := h
  have he := (dvd_mul_right p p).trans hd
  have hs : repLarge (2^a) x :=
    ⟨p,Nat.mem_primeFactors.mpr ⟨hp,he,hx.ne'⟩,
      (lt_of_not_ge hl).trans_le (Nat.minFac_le_of_dvd hp.two_le he),hd⟩
  rw [repHeight,ite_eq_left hs]
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

/-- Charge each row once, preserving every negative partner. -/
theorem rep_rank_price {x N J a : ℕ} (hn : 0 < N) (ha : 1 ≤ a)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) :
    repPay N J a x ≤ (↑N.factorial:ℚ)*N *
      (repBase J a x + 2^J * repHeight N a x) := by
  have hv := rep_height_pos N a x
  have hb : 0 ≤ repBase J a x := by unfold repBase; split <;> positivity
  unfold repPay
  split
  · rename_i hc
    apply max_le _ (by positivity)
    rw [repBase,ite_eq_left hc.1]
    rcases hc.2 with h|h
    · refine (slot_low_debit hn hl hu h).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have h1 : (1:ℚ) ≤ a := by exact_mod_cast ha
      exact ((pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (Nat.sub_le J 3)).trans
        (le_mul_of_one_le_right (by positivity) h1)).trans (le_add_of_nonneg_right (by positivity))
    refine ((le_abs_self _).trans (rep_row_price hn hl hu hc.1)).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (rep_height_price hn (Nat.zero_lt_of_lt hl) h) (by positivity)
  positivity


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
