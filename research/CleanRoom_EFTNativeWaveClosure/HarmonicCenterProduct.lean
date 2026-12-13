module

public import HarmonicUniformCharge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem slotH_mono : Monotone slotH := by
  exact monotone_nat_of_le_succ fun n => by
    rw [slotH_step]
    exact le_add_of_nonneg_right (by positivity)

theorem slotH_window {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    ((b:ℚ)-a)/b ≤ slotH b-slotH a ∧ slotH b-slotH a ≤ ((b:ℚ)-a)/a := by
  have hd : Disjoint (Finset.Icc 1 a) (Finset.Ioc a b) :=
    Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_Ioc.mp h').1.not_ge (Finset.mem_Icc.mp h).2
  have he : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Ioc a b := by
    ext n
    rw [Finset.mem_union,Finset.mem_Icc,Finset.mem_Icc,Finset.mem_Ioc]
    exact ⟨fun h => (le_or_gt n a).imp (fun hh => ⟨h.1,hh⟩) (fun hh => ⟨hh,h.2⟩),
      fun h => h.elim (fun hh => ⟨hh.1,hh.2.trans hab⟩) (fun hh => ⟨ha.trans_le hh.1.le,hh.2⟩)⟩
  have hl : (∑ _n ∈ Finset.Ioc a b,(1:ℚ)/b) ≤ ∑ n ∈ Finset.Ioc a b,(1:ℚ)/n :=
    Finset.sum_le_sum fun n h => one_div_le_one_div_of_le
      (by exact_mod_cast (ha.trans_le (Finset.mem_Ioc.mp h).1.le : 1 ≤ n))
      (by exact_mod_cast (Finset.mem_Ioc.mp h).2)
  have hu : (∑ n ∈ Finset.Ioc a b,(1:ℚ)/n) ≤ ∑ _n ∈ Finset.Ioc a b,(1:ℚ)/a :=
    Finset.sum_le_sum fun n h => one_div_le_one_div_of_le
      (by positivity) (by exact_mod_cast (Finset.mem_Ioc.mp h).1.le)
  unfold slotH
  rw [he,Finset.sum_union hd,add_sub_cancel_left]
  simpa only [Finset.sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.cast_sub hab,
    ← mul_div_assoc,mul_one] using And.intro hl hu

theorem slotH_dilate {p m n : ℕ} (hp : 0 < p) (hm : 0 < m) (h : m ≤ n) :
    slotH (p*m)-slotH m ≤ slotH (p*n)-slotH n := by
  induction n,h using Nat.le_induction with
  | base => exact le_rfl
  | succ t ht ih =>
    have ht' := hm.trans_le ht
    have hh := (slotH_window (Nat.mul_pos hp ht')
      (Nat.mul_le_mul_left p (Nat.le_succ t))).1
    have he : ((↑(p*(t+1)):ℚ)-↑(p*t))/↑(p*(t+1)) = 1/((t:ℚ)+1) := by
      push_cast
      field_simp
      ring
    rw [he] at hh
    rw [slotH_step t]
    linarith only [ih,hh]

theorem slot_center_mono (N : ℕ) : Monotone (slotCenter N) :=
  fun _ _ h => sub_le_sub (slotH_mono (Nat.mul_le_mul_right N
    (Nat.mul_le_mul_right N h))) le_rfl

theorem slot_center_nonneg (N : ℕ) {q : ℕ} (hq : 0 < q) : 0 ≤ slotCenter N q := by
  simpa [slotCenter] using slot_center_mono N (show 1 ≤ q from hq)

theorem slot_center_product {N q r : ℕ} (hn : 0 < N) (hq : 0 < q) (hr : 0 < r) :
    slotCenter N q+slotCenter N r ≤ slotCenter N (q*r) := by
  have hh := slotH_dilate hq (Nat.mul_pos hn hn) (Nat.le_mul_of_pos_left _ hr)
  unfold slotCenter
  simp only [mul_assoc] at hh ⊢
  linarith only [hh]

theorem slot_center_row {N x : ℕ} (hn : 0 < N) (hx : 0 < x) {P : Finset ℕ}
    (hP : P ⊆ x.primeFactors) :
    (∑ q ∈ P,slotCenter N q) ≤ slotCenter N x := by
  have hp : ∀ q ∈ P,0 < q := fun q h => (Nat.prime_of_mem_primeFactors (hP h)).pos
  have hf : (∑ q ∈ P,slotCenter N q) ≤ slotCenter N (∏ q ∈ P,q) := by
    clear hP
    induction P using Finset.induction_on with
    | empty => simp [slotCenter]
    | @insert q S h ih =>
      have hS : ∀ p ∈ S,0 < p := fun p h => hp p (Finset.mem_insert_of_mem h)
      rw [Finset.sum_insert h,Finset.prod_insert h]
      exact (add_le_add le_rfl (ih hS)).trans
        (slot_center_product hn (hp q (Finset.mem_insert_self _ _)) (Finset.prod_pos hS))
  exact hf.trans (slot_center_mono _ (Nat.le_of_dvd hx
    ((Finset.prod_dvd_prod_of_subset _ _ id hP).trans (Nat.prod_primeFactors_dvd _))))

theorem slot_center_octave {N : ℕ} (hn : 0 < N) (a : ℕ) :
    slotCenter N (2^a) ≤ a := by
  induction a with
  | zero => simp [slotCenter]
  | succ a ih =>
    let t := 2^a*N*N
    have ht : 0 < t := by unfold t; positivity
    have hv := (slotH_window ht (Nat.le_mul_of_pos_left t (show 0<2 by norm_num))).2
    have he : ((↑(2*t):ℚ)-t)/t=1 := by push_cast; field_simp; ring
    rw [he] at hv
    unfold slotCenter at ih ⊢
    rw [pow_succ',mul_assoc 2,mul_assoc 2,Nat.cast_add,Nat.cast_one]
    change slotH (2*t)-slotH (N*N) ≤ _
    linarith only [hv,ih]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
