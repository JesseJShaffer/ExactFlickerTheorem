module

public import InsideQuintetStar

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- The terminal cofactor need not be tested for its rank or exponents.
Only the marked squarefree product has to cross the square frontier. -/
def freeInside (N : ℕ) (S : Finset ℕ) (F : ℕ → ℕ → ℕ → ℚ) : ℚ :=
  threeSum S (fun a c b =>
    if (∏ p ∈ a, p) ≤ N ∧ (∏ p ∈ c, p) ≤ N ∧
      N < (∏ p ∈ a, p)*(∏ p ∈ c, p)
    then F a.card c.card b.card else 0)

private theorem free_long {F : ℕ → ℕ → ℕ → ℚ} (h : threeStep F)
    {S : Finset ℕ} (hs : S.Nonempty) (N : ℕ) :
    threeSum S (fun a c b => if N < ∏ p ∈ a, p then F a.card c.card b.card else 0) =
      -fullShadowLow S N * ((-1:ℚ)^S.card * F S.card 0 0) := by
  rw [full_shadow_low_neg_high hs,neg_neg,shadowDivisorWeight,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hm := Finset.mem_powerset.mp ha
  by_cases hg : N < ∏ p ∈ a, p
  · simp only [ite_eq_left hg,mul_one]
    have hi := three_split_eval h (S \ a) a.card 0 0
    have hc : a.card + (S \ a).card = S.card := by
      rw [Finset.card_sdiff_of_subset hm, Nat.add_sub_of_le (Finset.card_le_card hm)]
    simp only [Nat.zero_add,hc] at hi
    rw [hi,← mul_assoc,← pow_add,← hc,← add_assoc, pow_add, pow_add, ← mul_pow]
    norm_num
  · simp [hg]

private theorem free_joint_short {F : ℕ → ℕ → ℕ → ℚ} (h : threeStep F)
    (S : Finset ℕ) (N : ℕ) :
    threeSum S (fun a c b => if (∏ p ∈ a, p)*(∏ p ∈ c, p) ≤ N
      then F a.card c.card b.card else 0) = fullShadowLow S N * F 0 0 S.card := by
  have hs : threeStep (fun i j k => F j k i) := by
    intro i j k
    linarith only [h j k i]
  rw [three_last,three_swap]
  let g (t : Finset ℕ) : ℚ :=
    (-1:ℚ)^t.card * (if (∏ p ∈ t, p) ≤ N then 1 else 0) * F 0 0 S.card
  calc
    _ = ∑ b ∈ S.powerset, g (S \ b) := by
      refine Finset.sum_congr rfl fun b hb => ?_
      have he : b.card + (S \ b).card = S.card := by
        have ht := Finset.mem_powerset.mp hb
        rw [Finset.card_sdiff_of_subset ht,Nat.add_sub_of_le (Finset.card_le_card ht)]
      have hh := three_split_eval hs (S \ b) b.card 0 0
      simp only [Nat.zero_add,he] at hh
      dsimp only [g]
      by_cases ht : (∏ p ∈ S \ b, p) ≤ N
      · rw [ite_eq_left ht,mul_one,← hh]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [mul_comm (∏ p ∈ a, p),Finset.prod_sdiff (Finset.mem_powerset.mp ha),ite_eq_left ht]
      · rw [ite_eq_right ht,mul_zero,zero_mul]
        refine Finset.sum_eq_zero fun a ha => ?_
        rw [mul_comm (∏ p ∈ a, p),Finset.prod_sdiff (Finset.mem_powerset.mp ha),ite_eq_right ht]
    _ = _ := by rw [three_complement,fullShadowLow,shadowDivisorWeight,Finset.sum_mul]

private theorem free_clips {a b c N : ℕ} (w : ℚ) (hl : 0 < b*c*a)
    (hu : b*c*a < (N+1)*(N+1)) :
    (if a ≤ N ∧ c ≤ N ∧ N < a*c then w else 0) =
    w - (if N < a then w else 0) - (if N < c then w else 0) -
      (if a*c ≤ N then w else 0) := by
  have hb : 1 ≤ b := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hl)
  have hc : 1 ≤ c := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right hl)
  have ha : 1 ≤ a := Nat.pos_of_mul_pos_left hl
  have ac : N < a → N < c → False := fun x y =>
    hu.not_ge (by simpa using Nat.mul_le_mul (Nat.mul_le_mul hb y) x)
  have h1 := Nat.le_mul_of_pos_right a hc
  have h2 := Nat.le_mul_of_pos_left c ha
  split_ifs <;> first | ring1 | grind

theorem free_inside_eval {F : ℕ → ℕ → ℕ → ℚ} (h : threeStep F)
    {S : Finset ℕ} {N : ℕ} (hs : S.Nonempty)
    (hl : 0 < ∏ p ∈ S, p) (hu : (∏ p ∈ S, p) < (N+1)*(N+1)) :
    freeInside N S F = fullShadowLow S N *
      ((-1:ℚ)^S.card * (F S.card 0 0 + F 0 S.card 0) - F 0 0 S.card) := by
  have h2 : threeStep (fun i j k => F j i k) := by
    intro i j k
    linarith only [h j i k]
  have hc := free_long h2 hs N
  rw [three_swap] at hc
  calc
    _ = threeSum S (fun a c b => F a.card c.card b.card) -
        threeSum S (fun a c b => if N < ∏ p ∈ a, p then F a.card c.card b.card else 0) -
        threeSum S (fun a c b => if N < ∏ p ∈ c, p then F a.card c.card b.card else 0) -
        threeSum S (fun a c b => if (∏ p ∈ a, p)*(∏ p ∈ c, p) ≤ N
          then F a.card c.card b.card else 0) := by
      unfold freeInside threeSum
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a h1 => Finset.sum_congr rfl fun c hc' => ?_
      have hm : (∏ p ∈ (S \ a) \ c, p)*(∏ p ∈ c, p)*(∏ p ∈ a, p) = ∏ p ∈ S, p := by
        rw [Finset.prod_sdiff (Finset.mem_powerset.mp hc'),
          Finset.prod_sdiff (Finset.mem_powerset.mp h1)]
      exact free_clips _ (hl.trans_eq hm.symm) (hm.trans_lt hu)
    _ = _ := by rw [three_total h hs,free_long h hs,hc,free_joint_short h]; ring

def insideAxis (J k : ℕ) : ℚ :=
  (-1:ℚ)^k * (insideMask J k 0 + insideMask J 0 k)

def freeRead (N J : ℕ) (S : Finset ℕ) : ℚ :=
  freeInside N S (fun i j _ => insideMask J i j)

theorem inside_odd_cancel {S : Finset ℕ} {J : ℕ} (ho : Odd S.card)
    (h1 : 1 < S.card) (h2 : S.card < 2*J) : insideAxis J S.card = 0 := by
  have hi := inside_odd_axis J ho
  have h0 : insideMask J 0 0 = 1 := by rw [insideMask,insideEdge,ite_eq_left rfl]
  rw [h0, insideTarget,ite_eq_left (And.intro h1 h2)] at hi
  unfold insideAxis
  rw [show insideMask J S.card 0 + insideMask J 0 S.card = 0 by linarith only [hi],mul_zero]

/-- A signed charge only for incomplete products above the short frontier.
Every retained odd rank has coefficient zero, including repeated rows. -/
def freeRepeat (N J x : ℕ) (S : Finset ℕ) : ℚ :=
  if (∏ p ∈ S, p) ≠ x ∧ N < ∏ p ∈ S, p then fullShadowLow S N * insideAxis J S.card else 0

theorem free_odd_repeat {N J x : ℕ} {S : Finset ℕ} (ho : Odd S.card)
    (h1 : 1 < S.card) (h2 : S.card < 2*J) :
    freeRepeat N J x S = 0 := by
  simp [freeRepeat,inside_odd_cancel ho h1 h2]

theorem free_early_exact (J : ℕ) {N x : ℕ} (hn : 1 ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) :
    let S := sharpFrontierSources N x;
    -earlyCorrection N J x S = freeRead N J S - freeRepeat N J x S := by
  intro S
  have hp : ∀ p ∈ S, 0 < p := fun _ h => (Finset.mem_filter.mp h).2.1.pos
  have hx := Nat.zero_lt_of_lt hl
  have hs : S ⊆ x.primeFactors := by
    intro p h
    have hm := (Finset.mem_filter.mp h).2
    exact (Nat.mem_primeFactors_of_ne_zero hx.ne').mpr ⟨hm.1,hm.2.1⟩
  have hub := lt_of_le_of_lt (Nat.le_of_dvd hx ((Finset.prod_dvd_prod_of_subset
      S x.primeFactors id hs).trans (Nat.prod_primeFactors_dvd x))) hu
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h,earlyCorrection,freeRead,freeInside,threeSum,freeRepeat,Nat.not_lt.mpr hn]
  have h0 : insideMask J 0 0 = 1 := by rw [insideMask,insideEdge,ite_eq_left rfl]
  have he : freeRead N J S = fullShadowLow S N * (insideAxis J S.card-1) := by
    rw [freeRead,free_inside_eval (inside_mask_step J) h (Finset.prod_pos hp) hub,h0]
    rfl
  rw [he]
  by_cases hd : (∏ p ∈ S, p) = x
  · have hh := hl.trans_eq hd.symm
    have ha := inside_early_exact J hn hl hu
    change -earlyCorrection N J x S = placedInsideRead N J x S - repeatSkin N x S at ha
    rw [ha,placedInsideRead,ite_eq_left hd,inside_rank_projection J h hh hub]
    simp only [freeRepeat,repeatSkin,hd,ne_eq,not_true_eq_false,false_and,ite_false,sub_zero]
    rcases Nat.even_or_odd S.card with hev|ho
    · rw [even_full_shadow_square_midpoint h hev hh hub]
      ring
    · rw [insideAxis,ho.neg_one_pow,← inside_odd_axis J ho,h0]
      ring
  · simp only [freeRepeat,earlyCorrection,hd,h,ne_eq,not_false_eq_true,true_or,true_and,ite_true]
    by_cases he' : N < ∏ p ∈ S, p
    · rw [ite_eq_left he']
      ring
    · rw [ite_eq_right he',inside_shadow_zero h hp (Nat.le_of_not_gt he')]
      ring

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
