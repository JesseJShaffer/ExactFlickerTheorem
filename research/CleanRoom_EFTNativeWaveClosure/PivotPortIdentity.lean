module

public import PivotPortGeometry

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


theorem port_dvd_labels {t : Finset ℕ} {q : ℕ}
    (hp : q.Prime) (h : ∀ p ∈ t, p.Prime) :
    q ∣ (∏ p ∈ t, p) ↔ q ∈ t := by
  refine ⟨?_,fun hq => Finset.dvd_prod_of_mem id hq⟩
  induction t using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert p t he ih =>
    rw [Finset.prod_insert he]
    intro hd
    rcases hp.dvd_or_dvd hd with hq|hq
    · have hp' := h p (Finset.mem_insert_self _ _)
      have heq := (hp'.eq_one_or_self_of_dvd _ hq).resolve_left hp.ne_one
      exact Finset.mem_insert.mpr (Or.inl heq)
    · exact Finset.mem_insert_of_mem (ih (fun a ha => h a (Finset.mem_insert_of_mem ha)) hq)

theorem port_short_label {N x : ℕ} (hl : N*N < x)
    {t : Finset ℕ} (ht : t ∈ (pooledBank N).powerset) :
    (∏ p ∈ t, p) ∣ x ↔ t ∈ (sharpFrontierSources N x).powerset := by
  rw [Finset.mem_powerset]
  constructor
  · intro hd p hp
    obtain ⟨hm,hp'⟩ := Finset.mem_filter.mp (Finset.mem_powerset.mp ht hp)
    have hle := (Finset.mem_Icc.mp hm).2
    exact Finset.mem_filter.mpr ⟨hm,hp',(Finset.dvd_prod_of_mem id hp).trans hd,
      (Nat.mul_le_mul hle hle).trans hl.le⟩
  · intro h
    have he : t ⊆ x.primeFactors := by
      intro p hp
      have ha := (Finset.mem_filter.mp (h hp)).2
      exact (Nat.mem_primeFactors_of_ne_zero (Nat.zero_lt_of_lt hl).ne').mpr ⟨ha.1,ha.2.1⟩
    exact (Finset.prod_dvd_prod_of_subset t x.primeFactors id he).trans (Nat.prod_primeFactors_dvd x)

theorem port_composite_source {N x : ℕ} (hn : 1 ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) (hc : ¬ x.Prime) :
    x.minFac ∈ sharpFrontierSources N x := by
  have hx : 1 < x := by nlinarith
  have hp := Nat.minFac_prime hx.ne'
  have hq := Nat.minFac_sq_le_self (Nat.zero_lt_of_lt hx) hc
  rw [sq] at hq
  have he : x.minFac ≤ N := by
    by_contra! hf
    exact hu.not_ge ((Nat.mul_le_mul hf hf).trans hq)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le,he⟩,hp,Nat.minFac_dvd x,hq⟩

theorem port_gate_on_row {N x : ℕ} {t : Finset ℕ} (hn : 1 ≤ N)
    (hl : N*N < x) (hq : x.minFac ∈ sharpFrontierSources N x)
    (ht : t ∈ (sharpFrontierSources N x).powerset) :
    let m := ∏ p ∈ t, p;
    portGate N m (x/m) ↔ x.minFac ∉ t ∧ m ≤ N ∧ N < x.minFac*m := by
  intro m
  have hp : ∀ p ∈ t, p.Prime := fun _ h =>
    (Finset.mem_filter.mp (Finset.mem_powerset.mp ht h)).2.1
  have hx : 1 < x := by nlinarith
  rcases t.eq_empty_or_nonempty with he|he
  · have hm : m = 1 := by simp [m,he]
    have hy := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
    simp [portGate,hm,hy.not_gt]
  have hm : 1 < m := by
    obtain ⟨a,ha⟩ := he
    have hp' : 0 < m := Finset.prod_pos (fun p h => (hp p h).pos)
    exact (hp a ha).two_le.trans (Nat.le_of_dvd hp' (Finset.dvd_prod_of_mem id ha))
  have hd : m ∣ x := (port_short_label hl (Finset.mem_powerset.mpr (by
    intro p h
    obtain ⟨hb,hb'⟩ := Finset.mem_filter.mp (Finset.mem_powerset.mp ht h)
    exact Finset.mem_filter.mpr ⟨hb,hb'.1⟩))).mpr ht
  have heq : x = m*(x/m) := (Nat.mul_div_cancel' hd).symm
  by_cases hs : m ≤ N
  · have hu : 1 < x/m := hn.trans_lt (lt_of_not_ge fun h =>
      hl.not_ge (heq.le.trans (Nat.mul_le_mul hs h)))
    have hh := port_first_iff heq hx hm hu
    have hdiv : x.minFac ∣ m ↔ x.minFac ∈ t := port_dvd_labels (Nat.minFac_prime hx.ne') hp
    rw [portGate,hh]
    by_cases hg : x.minFac ∣ m
    · simp [hg,hdiv.mp hg]
    · have hr := port_first_eq heq hx hu hg
      rw [← hr,mul_comm m]
      simp [hg,mt hdiv.mpr hg]
  · simp [portGate,hs]

def portPrice (N x : ℕ) (t : Finset ℕ) : ℚ :=
  let m := ∏ v ∈ t, v
  (-1:ℚ)^t.card * (if portGate N m (x/m) then 1 else 0)

/-- Full correction with no terminal primality, squarefree, or rank premise. -/
theorem port_signed_row {N x : ℕ} (hn : 1 ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) :
    let S := sharpFrontierSources N x;
    fullShadowLow S N - (∑ t ∈ S.powerset, portPrice N x t) =
      if x.Prime then 1 else 0 := by
  intro S
  by_cases hc : x.Prime
  · have he : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hm,hp'⟩ := Finset.mem_filter.mp hp
      have hp1 := (hc.eq_one_or_self_of_dvd _ hp'.2.1).resolve_left hp'.1.ne_one
      have hN := (Finset.mem_Icc.mp hm).2
      nlinarith
    simp [he,hc,fullShadowLow,shadowDivisorWeight,portPrice,portGate,hn,hc.ne_zero]
  have hq : x.minFac ∈ S := port_composite_source hn hl hu hc
  rw [ite_eq_right hc,sub_eq_zero,pivot_edge_read N hq (Nat.minFac_prime
    (show x ≠ 1 by nlinarith)).pos,edge_charge_balance,shadowDivisorWeight]
  have hh : (S.erase x.minFac).powerset =
      S.powerset.filter (fun t => x.minFac ∉ t) := by
    ext t
    simp only [Finset.mem_powerset,Finset.mem_filter,Finset.subset_erase]
  rw [hh,Finset.sum_filter]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hg := port_gate_on_row hn hl hq ht
  dsimp only at hg
  simp only [portPrice,hg,pivotEdge]
  by_cases h : x.minFac ∈ t <;> simp [h]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
