module

public import PivotPortFrame

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


/-- The other short label is forced to be a prime on the open cube side.
The given product may have repeated prime factors. -/
theorem port_cube_partner {N x m : ℕ}
    (hn : 1 ≤ N) (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (hd : m ∣ x) (hfree : ¬ x.minFac ∣ m) (hm : m ≤ N) (hq : N < x.minFac*m)
    (hbig : x.minFac^2 < m) (hc : x < m*x.minFac^3) :
    ∃ b : ℕ, b.Prime ∧ x.minFac < b ∧ b ≤ N ∧ N < x.minFac*b ∧
      b < x.minFac^2 ∧ x = m * (x.minFac*b) := by
  let q := x.minFac
  have hx : 1 < x := by nlinarith only [hn,hl]
  have hp : q.Prime := Nat.minFac_prime hx.ne'
  have he : x = m*(x/m) := (Nat.mul_div_cancel' hd).symm
  have hv : q ∣ x/m :=
    (hp.dvd_or_dvd (show q ∣ m*(x/m) by rw [← he]; exact Nat.minFac_dvd _)).resolve_left hfree
  obtain ⟨b,hb⟩ := hv
  have hxb : x = m*(q*b) := he.trans (congrArg (m * ·) hb)
  have hN : N < q*b := lt_of_not_ge fun h => hl.not_ge (hxb.le.trans (Nat.mul_le_mul hm h))
  have hq' : q < b := by
    by_contra! h
    exact hN.not_ge ((Nat.mul_le_mul_left q h).trans (by rw [← sq]; exact hbig.le.trans hm))
  have hbN : b ≤ N := by
    by_contra! h
    have h' : (q*m)*b = x := by rw [hxb]; ring
    exact hu.not_ge ((Nat.mul_le_mul hq h).trans_eq h')
  have hsmall : b < q^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := q)
    apply Nat.lt_of_mul_lt_mul_left (a := m)
    rw [← hxb,← pow_succ']
    exact hc
  have hpr : b.Prime := by
    by_contra hh
    have hb' := hp.one_lt.trans hq'
    have hv' : b ∣ x := ⟨m*q, by rw [hxb]; ring⟩
    have hmin : q ≤ b.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hb'.ne').two_le
      ((Nat.minFac_dvd _).trans hv')
    exact hsmall.not_ge ((Nat.pow_le_pow_left hmin 2).trans
      (Nat.minFac_sq_le_self (Nat.zero_lt_of_lt hb') hh))
  exact ⟨b,hpr,hq',hbN,hN,hsmall,hxb⟩

/-- Support and parity of a positive charge against the count. -/
theorem port_debit_shape {N x : ℕ} (hn : 1 ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1))
    {t : Finset ℕ} (ht : t ∈ (sharpFrontierSources N x).powerset)
    (h : 0 < portCap N x 3 t) :
    let m := ∏ p ∈ t, p;
    m ∣ x ∧ ¬ x.minFac ∣ m ∧ m ≤ N ∧ N < x.minFac*m ∧ x.minFac^2 < m ∧
      portCap N x 3 t = 1 := by
  intro m
  have hg : portGate N m (x/m) := by
    by_contra he
    unfold m at he
    simp [portCap,portPrice,he] at h
  have he : Even t.card := by
    by_contra ho
    have ho' := Nat.not_even_iff_odd.mp ho
    unfold m at hg
    simp only [portCap,portPrice,ho'.neg_one_pow,ite_eq_left hg] at h
    split at h <;> norm_num at h
  have he1 : portCap N x 3 t = 1 := by
    unfold m at hg
    simp [portCap,portPrice,hg,he.neg_one_pow,Nat.not_odd_iff_even.mpr he]
  have hx : 1 < x := by nlinarith
  have hm : ∀ p ∈ t, p.Prime := fun _ h' =>
    (Finset.mem_filter.mp (Finset.mem_powerset.mp ht h')).2.1
  have he2 : 2 ≤ t.card := by
    have hne : t.Nonempty := by
      by_contra h'
      have hx' : m = 1 := by simp [m,Finset.not_nonempty_iff_eq_empty.mp h']
      have hn' := hg.2.2
      rw [hx',Nat.div_one] at hn'
      have h2 := (Nat.minFac_prime hx.ne').two_le
      simp at hn'
      linarith
    have hp := Finset.card_pos.mpr hne
    obtain ⟨i,hi⟩ := he
    have hi' : 1 ≤ i := by linarith
    linarith
  have hc : ¬ x.Prime := by
    intro hp
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < t.card by linarith)
    obtain ⟨ha',hd⟩ := Finset.mem_filter.mp (Finset.mem_powerset.mp ht ha)
    have he' := (hp.eq_one_or_self_of_dvd a hd.2.1).resolve_left (hm a ha).ne_one
    have hN := (Finset.mem_Icc.mp ha').2
    nlinarith
  have hq := port_composite_source hn hl hu hc
  obtain ⟨hnq,hN,hq'⟩ := (port_gate_on_row hn hl hq ht).mp hg
  have hb : t ∈ (pooledBank N).powerset := Finset.mem_powerset.mpr (by
    intro p hv
    obtain ⟨h',h''⟩ := Finset.mem_filter.mp (Finset.mem_powerset.mp ht hv)
    exact Finset.mem_filter.mpr ⟨h',h''.1⟩)
  have hd := (port_short_label hl hb).mpr ht
  have hp := Nat.minFac_prime hx.ne'
  have hs : ¬ x.minFac ∣ m := mt (port_dvd_labels hp hm).mp hnq
  have ha : x.minFac < m.minFac :=
    lt_of_le_of_ne (Nat.minFac_le_of_dvd (Nat.minFac_prime (show m ≠ 1 by
      intro he'
      have hn' : N < x.minFac*m := hq'
      rw [he',mul_one] at hn'
      exact hn'.not_ge (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2)).two_le
        ((Nat.minFac_dvd _).trans hd)) (fun h' => hs (by rw [h']; exact Nat.minFac_dvd _))
  have hprod : m.minFac ^ t.card ≤ m := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun p hv =>
      Nat.minFac_le_of_dvd (hm p hv).two_le (Finset.dvd_prod_of_mem id hv)
  have hbig := (Nat.pow_lt_pow_left ha (by norm_num : 2 ≠ (0:ℕ))).trans_le
    ((Nat.pow_le_pow_right (hp.pos.trans ha) he2).trans hprod)
  exact ⟨hd,hs,hN,hq',hbig,he1⟩

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
