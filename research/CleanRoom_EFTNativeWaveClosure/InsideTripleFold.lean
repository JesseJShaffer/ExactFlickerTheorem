module

public import InteriorPrimeFloor

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- The three choices for placing the next distinct label sum to zero. -/
def threeStep (F : ℕ → ℕ → ℕ → ℚ) : Prop :=
  ∀ i j k, F (i+1) j k + F i (j+1) k + F i j (k+1) = 0

/-- Ordered disjoint assignments of all labels. The third set is forced. -/
def threeSum (S : Finset ℕ) (f : Finset ℕ → Finset ℕ → Finset ℕ → ℚ) : ℚ :=
  ∑ a ∈ S.powerset, ∑ c ∈ (S \ a).powerset, f a c ((S \ a) \ c)

theorem three_complement (S : Finset ℕ) (f : Finset ℕ → ℚ) :
    (∑ a ∈ S.powerset, f (S \ a)) = ∑ a ∈ S.powerset, f a := by
  refine Finset.sum_bij (fun t _ => S \ t) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun _ _ => Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro t ht s hs h
    simpa only [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp ht),
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hs)] using
        congrArg (fun r => S \ r) h
  · intro t ht
    exact ⟨S \ t, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp ht)⟩

theorem three_swap (S : Finset ℕ) (f : Finset ℕ → Finset ℕ → Finset ℕ → ℚ) :
    threeSum S f = threeSum S (fun a c b => f c a b) := by
  have hh (a : Finset ℕ) :
      (S \ a).powerset = S.powerset.filter (fun c => Disjoint c a) := by
    ext c
    simp only [Finset.mem_powerset,Finset.mem_filter,Finset.subset_sdiff]
  unfold threeSum
  simp_rw [hh,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  have hv : (S \ a) \ c = (S \ c) \ a := by
    ext i
    simp only [Finset.mem_sdiff]
    tauto
  rw [hv]
  split_ifs <;> first | rfl | tauto

theorem three_last (S : Finset ℕ) (f : Finset ℕ → Finset ℕ → Finset ℕ → ℚ) :
    threeSum S f = threeSum S (fun a c b => f a b c) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← three_complement (S \ a) (fun c => f a c ((S \ a) \ c))]
  exact Finset.sum_congr rfl fun c hc => by
    rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hc)]

theorem three_split_eval {F : ℕ → ℕ → ℕ → ℚ} (h : threeStep F) (T : Finset ℕ)
    (i j k : ℕ) :
    (∑ c ∈ T.powerset, F i (j+c.card) (k+(T \ c).card)) =
      (-1:ℚ)^T.card * F (i+T.card) j k := by
  induction T using Finset.induction_on generalizing i with
  | empty => simp
  | @insert p T hp ih =>
    rw [Finset.sum_powerset_insert hp,← Finset.sum_add_distrib,
      Finset.card_insert_of_notMem hp,pow_succ,← Nat.add_assoc,add_right_comm i T.card,
      mul_right_comm,← ih (i+1),mul_neg_one,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hn : p ∉ c := fun he => hp (Finset.mem_powerset.mp hc he)
    have he : insert p T \ c = insert p (T \ c) := by
      ext a
      simp only [Finset.mem_sdiff,Finset.mem_insert]
      grind
    have he' : insert p T \ insert p c = T \ c := by
      ext a
      simp only [Finset.mem_sdiff,Finset.mem_insert]
      grind
    rw [he,he',Finset.card_insert_of_notMem (show p ∉ T \ c from
      fun he => hp (Finset.mem_sdiff.mp he).1),Finset.card_insert_of_notMem hn,
      ← Nat.add_assoc,← Nat.add_assoc]
    linarith only [h i (j+c.card) (k+(T \ c).card)]

private theorem three_inner {F : ℕ → ℕ → ℕ → ℚ} (h : threeStep F)
    {S a : Finset ℕ} (ha : a ∈ S.powerset) :
    (∑ c ∈ (S \ a).powerset, F a.card c.card ((S \ a) \ c).card) =
    (-1:ℚ)^(S \ a).card * F S.card 0 0 := by
  have hm := Finset.mem_powerset.mp ha
  have hc : a.card + (S \ a).card = S.card := by
    rw [Finset.card_sdiff_of_subset hm, Nat.add_sub_of_le (Finset.card_le_card hm)]
  simpa only [Nat.zero_add,hc] using three_split_eval h (S \ a) a.card 0 0

theorem three_total {F : ℕ → ℕ → ℕ → ℚ} (h : threeStep F)
    {S : Finset ℕ} (hs : S.Nonempty) :
    threeSum S (fun a c b => F a.card c.card b.card) = 0 := by
  calc
    _ = ∑ a ∈ S.powerset, (-1:ℚ)^(S \ a).card * F S.card 0 0 :=
      Finset.sum_congr rfl fun _ ha => three_inner h ha
    _ = _ := (three_complement S (fun t => (-1:ℚ)^t.card * F S.card 0 0)).trans
      (shadow_constant_zero hs _)

theorem three_long {F : ℕ → ℕ → ℕ → ℚ} (h : threeStep F) {S : Finset ℕ} {N : ℕ}
    (hl : N*N < ∏ p ∈ S, p) (hu : (∏ p ∈ S, p) < (N+1)*(N+1)) :
    threeSum S (fun a c b => if N < ∏ p ∈ a, p then F a.card c.card b.card else 0) =
      fullShadowLow S N * F S.card 0 0 := by
  let g (t : Finset ℕ) : ℚ :=
    (-1:ℚ)^t.card * (if (∏ p ∈ t, p) ≤ N then 1 else 0) * F S.card 0 0
  calc
    _ = ∑ a ∈ S.powerset, g (S \ a) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have hm : (∏ p ∈ S \ a, p)*(∏ p ∈ a, p) = ∏ p ∈ S, p :=
        Finset.prod_sdiff (Finset.mem_powerset.mp ha)
      unfold g
      by_cases hg : N < ∏ p ∈ a, p
      · have he : (∏ p ∈ S \ a, p) ≤ N :=
          le_of_not_gt fun ht => hu.not_ge ((Nat.mul_le_mul ht hg).trans_eq hm)
        simp only [ite_eq_left he, ite_eq_left hg, mul_one]
        exact three_inner h ha
      · have he : ¬ (∏ p ∈ S \ a, p) ≤ N :=
          fun ht => hl.not_ge (hm.symm.le.trans (Nat.mul_le_mul ht (Nat.le_of_not_gt hg)))
        simp [hg,he]
    _ = _ := by
      rw [three_complement,fullShadowLow,shadowDivisorWeight,Finset.sum_mul]

def insideTriple (S : Finset ℕ) (N : ℕ) (F : ℕ → ℕ → ℕ → ℚ) : ℚ :=
  threeSum S (fun a c b =>
    if (∏ p ∈ a, p) ≤ N ∧ (∏ p ∈ c, p) ≤ N ∧ (∏ p ∈ b, p) ≤ N
    then F a.card c.card b.card else 0)

private theorem three_clips {a b c N : ℕ} (w : ℚ) (hl : N*N < b*c*a)
    (hu : b*c*a < (N+1)*(N+1)) :
    (if a ≤ N ∧ c ≤ N ∧ b ≤ N then w else 0) =
    w - (if N < a then w else 0) - (if N < c then w else 0) -
      (if N < b then w else 0) := by
  have hp : 0 < b*c*a := Nat.zero_lt_of_lt hl
  have hb : 1 ≤ b := (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hp))
  have hc : 1 ≤ c := (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right hp))
  have ha : 1 ≤ a := Nat.pos_of_mul_pos_left hp
  have ab : N < a → N < b → False := fun x y =>
    hu.not_ge (by simpa using Nat.mul_le_mul (Nat.mul_le_mul y hc) x)
  have ac : N < a → N < c → False := fun x y =>
    hu.not_ge (by simpa using Nat.mul_le_mul (Nat.mul_le_mul hb y) x)
  have bc : N < b → N < c → False := fun x y =>
    hu.not_ge (by simpa using Nat.mul_le_mul (Nat.mul_le_mul x y) ha)
  split_ifs <;> first | ring1 | grind

/-- The entire short triple sum reduces to three axis values.
The splitting relation is needed on ranks alone. -/
theorem inside_triple_fold {F : ℕ → ℕ → ℕ → ℚ} (h : threeStep F)
    {S : Finset ℕ} {N : ℕ} (hs : S.Nonempty)
    (hl : N*N < ∏ p ∈ S, p) (hu : (∏ p ∈ S, p) < (N+1)*(N+1)) :
    insideTriple S N F =
      -fullShadowLow S N * (F S.card 0 0 + F 0 S.card 0 + F 0 0 S.card) := by
  have h2 : threeStep (fun i j k => F j i k) := by
    intro i j k
    linarith only [h j i k]
  have h3 : threeStep (fun i j k => F j k i) := by
    intro i j k
    linarith only [h j k i]
  have ha := three_long h hl hu
  have hc := three_long h2 hl hu
  have hb := three_long h3 hl hu
  rw [three_swap] at hc
  rw [three_swap,three_last] at hb
  calc
    _ = threeSum S (fun a c b => F a.card c.card b.card) -
        threeSum S (fun a c b => if N < ∏ p ∈ a, p then F a.card c.card b.card else 0) -
        threeSum S (fun a c b => if N < ∏ p ∈ c, p then F a.card c.card b.card else 0) -
        threeSum S (fun a c b => if N < ∏ p ∈ b, p then F a.card c.card b.card else 0) := by
      unfold insideTriple threeSum
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a h1 => Finset.sum_congr rfl fun c hc' => ?_
      have hm : (∏ p ∈ (S \ a) \ c, p)*(∏ p ∈ c, p)*(∏ p ∈ a, p) = ∏ p ∈ S, p := by
        rw [Finset.prod_sdiff (Finset.mem_powerset.mp hc'),
          Finset.prod_sdiff (Finset.mem_powerset.mp h1)]
      exact three_clips _ (hl.trans_eq hm.symm) (hm.trans_lt hu)
    _ = _ := by rw [three_total h hs,ha,hc,hb]; ring

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
