module

public import InteriorLayerTransfer
public import Mathlib.Algebra.BigOperators.Intervals

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

private theorem alt_pascal (n j : ℕ) :
    ∑ i ∈ Finset.range (j+1), (-1:ℚ)^i * ((n+1).choose i : ℚ) =
      (-1:ℚ)^j * (n.choose j : ℚ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

/-- The upper half of a signed layer sum, oriented from the middle out. -/
def upperStripe (N j : ℕ) (S : Finset ℕ) : ℚ :=
  ∑ i ∈ Finset.range (j+1), (-1:ℚ)^i * shortLayer N (j+1+i) S

theorem interior_upper_split {S : Finset ℕ} {j N : ℕ} (hc : S.card = 2*j+1)
    (hl : N*N < ∏ p ∈ S, p) (hu : (∏ p ∈ S, p) < (N+1)*(N+1)) :
    fullShadowLow S N = (-1:ℚ)^j * (((2*j).choose j : ℚ) - 2*upperStripe N j S) := by
  let f := fun i : ℕ => (-1:ℚ)^i * shortLayer N i S
  have hg : ∑ i ∈ Finset.range (j+1), f (j+1+i) = -((-1:ℚ)^j)*upperStripe N j S := by
    unfold upperStripe
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold f
    rw [pow_add,pow_succ]
    ring
  have he :
      (∑ i ∈ Finset.range (j+1), f i) =
        (-1:ℚ)^j*((2*j).choose j : ℚ) - (-1:ℚ)^j*upperStripe N j S := by
    rw [← alt_pascal, upperStripe, Finset.mul_sum, ← Finset.sum_range_reflect f,
      ← Finset.sum_range_reflect (fun i => (-1:ℚ)^i * (((2*j)+1).choose i : ℚ)),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have he := short_layer_mirror (i := j-i) (j := j+1+i) (S := S)
      (by rw [hc]; have := Nat.sub_add_cancel hi'; linarith) hl hu
    have hs : (-1:ℚ)^j * (-1:ℚ)^i = (-1:ℚ)^(j-i) := by
      calc
        _ = (-1:ℚ)^((j-i)+i) * (-1:ℚ)^i := by rw [Nat.sub_add_cancel hi']
        _ = _ := by rw [pow_add,mul_assoc,← mul_pow]; norm_num
    rw [hc] at he
    unfold f
    rw [Nat.add_sub_cancel, ← mul_assoc, hs, ← he]
    ring
  rw [short_layer_signs, show S.card+1=(j+1)+(j+1) by linarith, Finset.sum_range_add]
  change (∑ i ∈ Finset.range (j+1), f i) + (∑ i ∈ Finset.range (j+1), f (j+1+i)) = _
  rw [hg,he]
  ring

private theorem alt_decreasing {f : ℕ → ℚ} (n : ℕ) (hp : ∀ i, 0 ≤ f i)
    (hm : ∀ i, f (i+1) ≤ f i) :
    0 ≤ ∑ i ∈ Finset.range n, (-1:ℚ)^i * f i ∧
    (∑ i ∈ Finset.range n, (-1:ℚ)^i * f i) ≤ f 0 := by
  induction n generalizing f with
  | zero => simpa using hp 0
  | succ n ih =>
    obtain ⟨ha,hb⟩ := ih (f := fun i => f (i+1)) (fun i => hp (i+1)) (fun i => hm (i+1))
    have ht : (∑ i ∈ Finset.range (n+1), (-1:ℚ)^i * f i) =
        f 0 - ∑ i ∈ Finset.range n, (-1:ℚ)^i * f (i+1) := by
      rw [Finset.sum_range_succ', pow_zero, one_mul,sub_eq_add_neg,← Finset.sum_neg_distrib, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ]
      ring
    rw [ht]
    exact ⟨sub_nonneg.mpr (hb.trans (hm 0)),sub_le_self _ ha⟩

theorem interior_upper_control {S : Finset ℕ} {j : ℕ} (N : ℕ) (hc : S.card = 2*j+1)
    (hp : ∀ p ∈ S, 0 < p) :
    shortLayer N (j+1) S - shortLayer N (j+2) S ≤ upperStripe N j S ∧
      upperStripe N j S ≤ shortLayer N (j+1) S := by
  let f := fun i => shortLayer N (j+2+i) S
  have hn (i : ℕ) : 0 ≤ shortLayer N i S := Nat.cast_nonneg _
  have hm (i : ℕ) : f (i+1) ≤ f i := by
    have he := interior_layer_pivots (i := j+2+i) N hp
    rw [hc] at he
    push_cast at he
    unfold f
    rw [← Nat.add_assoc]
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ)< (j:ℚ)+2+i+1)
    exact he.trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℚ) i]) (hn _))
  obtain ⟨ha,hb⟩ := alt_decreasing (f := f) j (fun _ => hn _) hm
  have ht : upperStripe N j S =
      shortLayer N (j+1) S - ∑ i ∈ Finset.range j, (-1:ℚ)^i * f i := by
    rw [upperStripe,Finset.sum_range_succ', pow_zero,one_mul,sub_eq_add_neg,
      ← Finset.sum_neg_distrib,add_comm,Nat.add_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold f
    rw [pow_succ, show j+1+(i+1) = j+2+i by linarith]
    ring
  rw [ht]
  exact ⟨sub_le_sub_left hb _,sub_le_self _ ha⟩

private theorem central_ratio (j : ℕ) :
    (2*(j:ℚ)+1) * ((2*j).choose j : ℚ) =
    ((j:ℚ)+1) * ((2*j+1).choose j : ℚ) := by
  have he := Nat.choose_mul_succ_eq (2*j) j
  have hd : 2*j+1-j = j+1 := Nat.sub_eq_of_eq_add (by ring)
  rw [hd, Nat.mul_comm _ (2*j+1), Nat.mul_comm _ (j+1)] at he
  exact_mod_cast he

private theorem layer_pair_balance {N j : ℕ} {S : Finset ℕ} (hc : S.card = 2*j+1)
    (hp : ∀ p ∈ S, 0 < p) (hl : N*N < ∏ p ∈ S, p)
    (hu : (∏ p ∈ S, p) < (N+1)*(N+1)) :
    (2*(j:ℚ)+1) * ((2*j).choose j : ℚ) =
        ((j:ℚ)+1) * (shortLayer N j S + shortLayer N (j+1) S) ∧
    shortLayer N (j+1) S ≤ shortLayer N j S := by
  have hm := short_layer_mirror (i := j) (j := j+1) (S := S) (by linarith) hl hu
  have hb := interior_odd_middle hc hp hu
  rw [Finset.card_powersetCard] at hb
  change (S.card.choose j : ℚ) ≤ 2*shortLayer N j S at hb
  constructor
  · rw [hm,hc,central_ratio]
  · linarith only [hm,hb]

/-- Keep the entire negative central coefficient before the high-layer charge. -/
theorem interior_lower_neighbor {N j : ℕ} {S : Finset ℕ} (hc : S.card = 2*j+1)
    (hp : ∀ p ∈ S, 0 < p) (hl : N*N < ∏ p ∈ S, p)
    (hu : (∏ p ∈ S, p) < (N+1)*(N+1)) (hj : Odd j) :
    fullShadowLow S N + ((2*j).choose j : ℚ) ≤ 2 * shortLayer N (j+1) S ∧
    (2*(j:ℚ)+1) * fullShadowLow S N ≤ 2*j*shortLayer N (j+1) S := by
  have he := interior_upper_split hc hl hu
  have hs : (-1:ℚ)^j = -1 := by
    obtain ⟨m,hm⟩ := hj
    rw [hm,pow_succ,pow_mul]
    norm_num
  rw [hs] at he
  have ht := (interior_upper_control N hc hp).2
  obtain ⟨hr,hm⟩ := layer_pair_balance hc hp hl hu
  have h : fullShadowLow S N + ((2*j).choose j : ℚ) ≤ 2 * shortLayer N (j+1) S := by
    linarith only [he,ht]
  exact ⟨h,by linarith only [hr,mul_le_mul_of_nonneg_left h (by positivity : (0:ℚ) ≤ 2*j+1),
    mul_le_mul_of_nonneg_left hm (by positivity : (0:ℚ) ≤ j+1)]⟩

private theorem even_face_arithmetic {j a b z w : ℚ} (hj : 2 ≤ j) (hb : 0 ≤ b)
    (ha : b ≤ a) (he : (2*j+1)*z=(j+1)*(a+b))
    (ht : (j+2)*w ≤ (j+2)*z-4*b) :
    (2*j-1)*w ≤ (2*j-2)*a := by
  have h1 : 0 ≤ (j+2)*(2*j*j-3*j-1)*(a-b) :=
    mul_nonneg (mul_nonneg (by linarith) (by nlinarith only [hj])) (sub_nonneg.mpr ha)
  have h2 : 0 ≤ 4*(3*j+1)*(j-1)*b :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hb
  have h3 := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ (2*j-1)*(2*j+1) from mul_nonneg (by linarith) (by linarith))
  have h4 := congrArg (fun t => (2*j-1)*(j+2)*t) he
  apply le_of_mul_le_mul_left _ (show 0 < (2*j+1)*(j+2) from mul_pos (by linarith) (by linarith))
  linarith only [h1,h2,h3,h4]

theorem interior_upper_neighbor {N j : ℕ} {S : Finset ℕ} (hc : S.card = 2*j+1)
    (hp : ∀ p ∈ S, 0 < p) (hl : N*N < ∏ p ∈ S, p)
    (hu : (∏ p ∈ S, p) < (N+1)*(N+1)) (hj : Even j) (h2 : 2 ≤ j) :
    (2*(j:ℚ)-1) * fullShadowLow S N ≤ (2*j-2)*shortLayer N j S := by
  have he := interior_upper_split hc hl hu
  have hs : (-1:ℚ)^j = 1 := by
    obtain ⟨m,hm⟩ := hj
    rw [hm,← two_mul,pow_mul]
    norm_num
  rw [hs,one_mul] at he
  have ht := (interior_upper_control N hc hp).1
  have hd := interior_layer_pivots (i := j+1) N hp
  rw [hc] at hd
  rw [show j+1+1 = j+2 by ring] at hd
  push_cast at hd
  obtain ⟨hr,hm⟩ := layer_pair_balance hc hp hl hu
  refine even_face_arithmetic (by exact_mod_cast h2) (show 0 ≤ shortLayer N (j+1) S from Nat.cast_nonneg _) hm hr ?_
  rw [he]
  linarith only [hd,mul_le_mul_of_nonneg_left ht (by positivity : (0:ℚ) ≤ j+2)]

/-- The adjacent odd source ranks 2h-1 and 2h+1 both pay from the same
short h-label set. A given physical row occupies only one rank. -/
theorem interior_even_face_union {N h : ℕ} {S : Finset ℕ} (he : Even h) (hh : 2 ≤ h)
    (hc : S.card+1 = 2*h ∨ S.card = 2*h+1)
    (hp : ∀ p ∈ S, 0 < p) (hl : N*N < ∏ p ∈ S, p)
    (hu : (∏ p ∈ S, p) < (N+1)*(N+1)) :
    (2*(h:ℚ)-1) * fullShadowLow S N ≤ (2*h-2)*shortLayer N h S := by
  rcases hc with hc | hc
  · cases h with
    | zero => nomatch hh
    | succ j =>
      have hj : Odd j := by
        obtain ⟨m,hm⟩ := he
        cases m with
        | zero => simp at hm
        | succ l => exact ⟨l,by linarith⟩
      have ht := (interior_lower_neighbor (j := j) (by linarith) hp hl hu hj).2
      push_cast
      linarith only [ht]
  · exact interior_upper_neighbor hc hp hl hu he hh

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
