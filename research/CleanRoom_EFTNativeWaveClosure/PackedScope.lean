module

public import PackedOuterBudget

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def packedScope (N J a x : ℕ) : Prop :=
  repScope J a x ∨ packedSquare (2^packedHeight x.primeFactors.card) x ∨ packedMulti N x

instance packedScopeTest (N J a x : ℕ) : Decidable (packedScope N J a x) := by
  unfold packedScope
  infer_instance

def packedPaid (N J a x : ℕ) : ℚ :=
  if packedScope N J a x then max (taperedDebit N N.factorial x) 0 else 0

theorem packed_least {T x : ℕ} (ht : 1 ≤ T) (hs : packedSquare T x) (hr : ¬repLarge T x) :
    x.minFac ≤ T := by
  obtain ⟨w,hw,hd⟩ := hs
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hw
  have hp := Nat.minFac_prime (ht.trans_lt hl).ne'
  have hh := (Nat.mul_dvd_mul (Nat.minFac_dvd w) (Nat.minFac_dvd w)).trans hd
  have hg := (dvd_mul_right w.minFac w.minFac).trans hh
  have hx := ((ht.trans hl.le).trans hu)
  by_contra! h
  exact hr ⟨w.minFac,Nat.mem_primeFactors.mpr ⟨hp,hg,Nat.ne_of_gt hx⟩,
    h.trans_le (Nat.minFac_le_of_dvd hp.two_le hg),hh⟩

theorem packed_paid_bound {N J a x : ℕ} (hn : 0 < N) (ha : 2*J+17 ≤ a)
    (hl : N*N < x) (hh : x < (N+1)*(N+1)) :
    packedPaid N J a x ≤ (↑N.factorial:ℚ)*N *
      (repBase J a x+(repFlex N x+packedExtra x))+packedOuterCharge N x := by
  have hb : 0 ≤ repBase J a x := by unfold repBase; split <;> positivity
  have hf := rep_flex_nonneg N x
  have ho := packed_outer_pos N x
  have he := packed_extra_nonneg x
  have hz : 0 ≤ (↑N.factorial:ℚ)*N := by positivity
  unfold packedPaid
  split
  · rename_i h
    rcases h with h|h
    · have hh' := rep_flex_union hn ha hl hh
      rw [repCharge,ite_eq_left h] at hh'
      linarith only [hh',ho,mul_nonneg hz he]
    apply max_le _ (by positivity)
    by_cases hr : repScope J a x
    · have hh' := rep_flex_union hn ha hl hh
      rw [repCharge,ite_eq_left hr] at hh'
      linarith only [(le_max_left _ _).trans hh',ho,mul_nonneg hz he]
    rcases h with hs|hm
    · have hnr : ¬repLarge (2^packedHeight x.primeFactors.card) x := fun hg => hr (Or.inr hg)
      have hg := packed_least (show 0 < 2^packedHeight x.primeFactors.card by positivity) hs hnr
      have hc := (slot_center_mono N hg).trans (slot_center_octave hn _)
      have he' := (rep_row_price hn hl hh le_rfl).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity)) hz)
      rw [packedExtra,ite_eq_left hs]
      linarith only [(le_abs_self _).trans he',ho,mul_nonneg hz hb,mul_nonneg hz hf]
    have ho' : taperedDebit N N.factorial x ≤ packedOuterCharge N x := by
      rw [packedOuterCharge,ite_eq_left hm]
      exact le_abs_self _
    exact ho'.trans (le_add_of_nonneg_left (by positivity))
  positivity


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
