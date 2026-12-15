import FrozenTrace
import CofactorPrefix
import OrderedPayments
import ExteriorGrid
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

lemma mark_preserved {p j x : ℕ} (hp : p.Coprime 30) (hx : p * (j+1) = x+1) :
    markStep j = markStep x := by
  have h (d : ℕ) (hd : d ∣ 30) : d ∣ p * (j+1) ↔ d ∣ j+1 :=
    ⟨(hp.of_dvd_right hd).symm.dvd_of_dvd_mul_left, fun e => dvd_mul_of_dvd_right e _⟩
  rw [mark_classes,mark_classes,← hx]
  simp only [Nat.coprime_mul_iff_left,and_iff_right hp,
    h 6 (by norm_num),h 10 (by norm_num),h 15 (by norm_num)]

lemma exterior_read {x p : ℕ} (h : p ∣ x+1) : p*(x/p+1) = x+1 := by
  have hl := Nat.mul_div_cancel' h
  rw [Nat.succ_div,ite_eq_left h] at hl
  exact hl

lemma one_frozen_read {N p q K x : ℕ} (hk : K ≤ N) (hp : p ∈ oldExterior N)
    (hq : q ∈ oldExterior N) (hd : p ∣ x+1) (he : q ∣ x+1) (hu : x/p < K) : q = p := by
  obtain ⟨_,_,hp'⟩ := exterior_source hp
  obtain ⟨hql,_,hq'⟩ := exterior_source hq
  rw [← exterior_read hd] at he
  rcases hq'.dvd_mul.mp he with h|h
  · exact ((Nat.dvd_prime hp').mp h).resolve_left hq'.ne_one
  · exact False.elim ((hql.not_ge ((Nat.le_of_dvd (Nat.succ_pos _) h).trans
      ((show x/p+1 ≤ K from hu).trans hk))))

/-- The whole bank changes by a single signed address bit even off the shell. -/
theorem trace_step {N K : ℕ} (hn : 30 ≤ N) (hk : K ≤ N) (x : ℕ) :
    frozenTrace N K (x+1) - frozenTrace N K x = 0 ∨
    frozenTrace N K (x+1) - frozenTrace N K x = markStep x := by
  rw [frozenTrace,frozenTrace,← sum_sub_distrib]
  simp_rw [trace_source_step]
  by_cases h : ∃ p ∈ oldExterior N, p ∣ x+1 ∧ 5 ≤ x/p ∧ x/p < K
  · obtain ⟨p,hp,hd,he,hu⟩ := h
    have hv := exterior_source hp
    have hc : p.Coprime 30 := hv.2.2.coprime_iff_not_dvd.mpr
      (fun e => (hn.trans_lt hv.1).not_ge (Nat.le_of_dvd (by norm_num) e))
    right
    rw [sum_eq_single_of_mem p hp,ite_eq_left ⟨hd,he,hu⟩,mark_preserved hc (exterior_read hd)]
    exact fun q hq hne => ite_eq_right (fun ht =>
      hne (one_frozen_read hk hp hq hd ht.1 hu))
  · exact Or.inl (sum_eq_zero fun p hp => ite_eq_right (fun ht => h ⟨p,hp,ht⟩))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
