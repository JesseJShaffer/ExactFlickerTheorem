import Goldbach.Research.PairedContinuation.LegendreShellFactorGeometry

/-! Bounds for all repeated-power addresses in one physical square shell. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ShellFactorGeometry

/-- At a fixed quotient, consecutive square multiples beyond the lower shell boundary
are farther apart than the rest of the physical shell. -/
theorem square_base_forced {s v d a : ℕ} (order : d ≤ a)
    (lo : s^2 < v*d^2) (hi : v*a^2 < (s+1)^2) : d=a := by
  have vp : 0<v := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at lo
  have vd : s < v*d := by
    by_contra! h
    have le := Nat.pow_le_pow_left h 2
    have extra := Nat.mul_le_mul_left (v*d^2) (Nat.succ_le_of_lt vp)
    nlinarith
  by_contra! ne
  have next := Nat.mul_le_mul_left v (Nat.pow_le_pow_left (Nat.succ_le_of_lt (lt_of_le_of_ne order ne)) 2)
  nlinarith

/-- The same one-root rule holds for every exponent at least two. -/
theorem power_base_forced {s v d a k : ℕ} (depth : 2≤k) (order : d≤a)
    (lo : s^2<v*d^k) (hi : v*a^k<(s+1)^2) : d=a := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le depth
  rw [pow_add] at lo hi
  apply square_base_forced (v:=v*d^j) order
  · simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using lo
  · have step := Nat.mul_le_mul_left (v*a^2) (Nat.pow_le_pow_left order j)
    calc (v*d^j)*a^2 = (v*a^2)*d^j := by ring
         _ ≤ (v*a^2)*a^j := step
         _ < _ := by simpa only [Nat.mul_assoc] using hi

/-- For small bases, count the actual quotient intervals. For large bases, charge a hit
to its single positive cofactor. Arbitrary species subsets and clipped subwindows are allowed. -/
theorem power_tail_cap {s k Z Y : ℕ} {T : Finset ℕ} (depth : 2 ≤ k)
    (clip : ∀ n ∈ T, s^2 < n ∧ n < (s+1)^2)
    (powerHit : ∀ n ∈ T, ∃ d, Z<d ∧ d^k ∣ n) :
    T.card ≤ (∑ d ∈ Finset.Ioc Z Y, ((s^2+2*s)/d^k-s^2/d^k)) + (s^2+2*s)/(Y+1)^k := by
  classical
  let H := s^2+2*s
  let small := fun d : ℕ => (Finset.Ioc (s^2/d^k) (H/d^k)).image (fun v => v*d^k)
  let large := fun v : ℕ => T.filter fun n => ∃ d, Y<d ∧ v*d^k=n
  let quotients := Finset.Icc 1 (H/(Y+1)^k)
  have one (v : ℕ) : (large v).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro n hn b hb
    obtain ⟨nt,d,_,pd⟩ := Finset.mem_filter.mp hn
    obtain ⟨bt,a,_,pa⟩ := Finset.mem_filter.mp hb
    have nr := clip n nt
    have br := clip b bt
    have eqn : d=a := by
      rcases le_total d a with ord|ord
      · exact power_base_forced depth ord (pd ▸ nr.1) (pa ▸ br.2)
      · exact (power_base_forced depth ord (pa ▸ br.1) (pd ▸ nr.2)).symm
    rw [← pd,← pa,eqn]
  have cover : T ⊆ (Finset.Ioc Z Y).biUnion small ∪ quotients.biUnion large := by
    intro n hn
    obtain ⟨d,zd,v,prod⟩ := powerHit n hn
    obtain ⟨lo,hi⟩ := clip n hn
    have dp : 0<d^k := Nat.pow_pos (by linarith : 0<d)
    have loc : v*d^k=n := by rw [prod,Nat.mul_comm]
    have inside : v*d^k ≤ H := by dsimp [H]; nlinarith
    by_cases dy : d≤Y
    · apply Finset.mem_union_left
      exact Finset.mem_biUnion.mpr ⟨d,Finset.mem_Ioc.mpr ⟨zd,dy⟩,Finset.mem_image.mpr ⟨v,
        Finset.mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul dp).mpr (loc ▸ lo),
        (Nat.le_div_iff_mul_le dp).mpr inside⟩,loc⟩⟩
    · apply Finset.mem_union_right
      have low : 1 ≤ v := by by_contra! hv; simp [Nat.lt_one_iff.mp hv] at loc; exact absurd (loc ▸ lo) (Nat.not_lt_zero _)
      have high := (Nat.mul_le_mul_left v (Nat.pow_le_pow_left (Nat.succ_le_of_lt (Nat.lt_of_not_ge dy)) k)).trans inside
      exact Finset.mem_biUnion.mpr ⟨v,Finset.mem_Icc.mpr ⟨low,(Nat.le_div_iff_mul_le
        (Nat.pow_pos (Nat.zero_lt_succ Y))).mpr high⟩,Finset.mem_filter.mpr ⟨hn,d,Nat.lt_of_not_ge dy,loc⟩⟩
  have smallCap : ((Finset.Ioc Z Y).biUnion small).card ≤ ∑ d ∈ Finset.Ioc Z Y, (H/d^k-s^2/d^k) := by
    apply Finset.card_biUnion_le.trans
    apply Finset.sum_le_sum
    intro d _
    exact Finset.card_image_le.trans (by rw [Nat.card_Ioc])
  have largeCap : (quotients.biUnion large).card ≤ H/(Y+1)^k := by
    have cap := (Finset.card_biUnion_le (s:=quotients) (t:=large)).trans
      (Finset.sum_le_sum (fun v _ => one v))
    simpa [quotients,Nat.card_Icc] using cap
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add smallCap largeCap))

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ShellFactorGeometry
