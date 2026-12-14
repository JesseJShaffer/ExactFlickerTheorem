module

public import QuintetPhysicalDebit
public import QuintetPairReweight
public import ReciprocalSelectivePivot

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- Five proper prime labels on the actual Flicker carrier. The price may
depend asymmetrically on each of the two labels of a projected pair. -/
theorem flicker_ten_prices {x N : ℕ} (hN : 1 ≤ N)
    (hs : Squarefree x) (hc : x.primeFactors.card = 5)
    (hp : ∀ p ∈ x.primeFactors, p ≤ N)
    (hl : N * N < x) (hu : x < (N+1)*(N+1))
    (g : ℚ → ℚ) (hg : ∀ t, 0 ≤ g t) {a b c d e : ℚ}
    (hy : a+b+c+d+e ≤ 0) :
    5 * max 0 (fullShadowLow (sharpFrontierSources N x) N) ≤ 3 *
      (quintetPairCharge g a b + quintetPairCharge g a c +
       quintetPairCharge g a d + quintetPairCharge g a e +
       quintetPairCharge g b c + quintetPairCharge g b d +
       quintetPairCharge g b e + quintetPairCharge g c d +
       quintetPairCharge g c e + quintetPairCharge g d e) := by
  have hh : sharpFrontierSources N x = x.primeFactors := by
    unfold sharpFrontierSources
    rw [← full_fold_proper_support (Nat.zero_lt_of_lt hl) hl.le, Finset.filter_eq_self.mpr hp]
  have hcap : (shortQuintetPairs (sharpFrontierSources N x) N).card ≤ 10 := by
    rw [hh]
    have h := Finset.card_filter_le (s := x.primeFactors.powersetCard 2)
      (fun t => (∏ p ∈ t, p) ≤ N)
    rwa [Finset.card_powersetCard, hc] at h
  refine (sharp_flicker_quintet_pair_debit hN hs hc hp hl hu).trans ?_
  exact mul_le_mul_of_nonneg_left
    ((show ((shortQuintetPairs (sharpFrontierSources N x) N).card : ℚ) ≤ 10 by
      exact_mod_cast hcap).trans (ten_pair_charge_cover g hg hy)) (by norm_num)

/-- The mask on the unused cofactor only needs the smaller head.
Here m can be any eligible pair, including one omitting the least source. -/
theorem charged_pair_flicker_lift {x N Y : ℕ} {t : Finset ℕ} (hx : 0 < x)
    (hN : N*N ≤ x) (ht : t ∈ shortQuintetPairs (sharpFrontierSources N x) N)
    (hhead : ∀ p ∈ x.primeFactors, Y < p) :
    let m := ∏ p ∈ t, p
    m * (x/m) = x ∧ (∀ p ∈ (x/m).primeFactors, Y < p) ∧
      ∀ p : ℕ, 0 < p → x % (m*p) = m * ((x/m) % p) := by
  intro m
  obtain ⟨hr,hcarry⟩ := sharp_short_pair_quotient_lift hx hN ht
  have he : m * (x/m) = x := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hr)
  refine ⟨he,?_,hcarry⟩
  intro p hp
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have hd' := dvd_mul_of_dvd_right hd m
  rw [he] at hd'
  exact hhead p (Nat.mem_primeFactors.mpr ⟨hpr,hd',hx.ne'⟩)

/-- Two source strata using the same projected pair never spend the same
cofactor slot. The two thresholds on the least label are disjoint. -/
theorem charged_pair_quotient_separation {x y N B : ℕ} {t : Finset ℕ}
    (hx : 0 < x) (hy : 0 < y) (hNx : N*N ≤ x) (hNy : N*N ≤ y)
    (htx : t ∈ shortQuintetPairs (sharpFrontierSources N x) N)
    (hty : t ∈ shortQuintetPairs (sharpFrontierSources N y) N)
    (ha : ∀ p ∈ x.primeFactors, B < p)
    (hb : ∃ p ∈ y.primeFactors, p ≤ B) :
    x / (∏ p ∈ t, p) ≠ y / (∏ p ∈ t, p) := by
  intro hh
  have ex := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero
    (sharp_short_pair_quotient_lift hx hNx htx).1)
  have ey := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero
    (sharp_short_pair_quotient_lift hy hNy hty).1)
  rw [hh,ey] at ex
  obtain ⟨p,hp,hb'⟩ := hb
  rw [ex] at hp
  exact (ha p hp).not_ge hb'

/-- The exact rational support for the smaller head on the ten-price band. -/
theorem ten_price_residual_room {a b : ℚ} (ha : 38/100 ≤ a) (hb : a ≤ b)
    (hcap : a+b ≤ 86/100) :
    352/1000 ≤ 997/1000-3*(a+b)/4 ∧ (997/1000-3*(a+b)/4)/2 < 215/1000 := by
  constructor <;> linarith

def fourSourcePrice (g : ℚ → ℚ) (a b : ℚ) : ℚ :=
  max 0 (1 - g a * (a+3*b) - g b * (b+3*a))

/-- The six pair prices cover the three complementary matches. -/
theorem four_source_cover (g : ℚ → ℚ) (hg : ∀ x, 0 ≤ g x)
    {a b c d : ℚ} (hs : a+b+c+d ≤ 0) :
    6 ≤ fourSourcePrice g a b + fourSourcePrice g a c + fourSourcePrice g a d +
      fourSourcePrice g b c + fourSourcePrice g b d + fourSourcePrice g c d := by
  have h := mul_nonpos_of_nonpos_of_nonneg hs
    (add_nonneg (add_nonneg (add_nonneg (hg a) (hg b)) (hg c)) (hg d))
  have hpair (x y : ℚ) : 1 - g x * (x+3*y) - g y * (y+3*x) ≤ fourSourcePrice g x y :=
    le_max_right _ _
  linarith only [h,hpair a b,hpair a c,hpair a d,hpair b c,hpair b d,hpair c d]

/-- A pair above the midpoint costs at most the two units lost when
that pair passes the physical square cut. -/
theorem four_source_long_price (g : ℚ → ℚ) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1/3)
    {a b : ℚ} (ha : -1 ≤ a) (hb : -1 ≤ b) (hs : 0 ≤ a+b) :
    fourSourcePrice g a b ≤ 2 := by
  have h (x y : ℚ) (hx : -1 ≤ x) (hy : 0 ≤ x+y) :
      -(2/3) ≤ g y * (y+3*x) := by
    have hl : -2 ≤ y+3*x := by linarith
    linarith [mul_le_mul_of_nonneg_left hl (hg y).1, (hg y).2]
  refine max_le (by norm_num) ?_
  rcases le_total a b with hl|hl
  · have hh : 0 ≤ a+3*b := by linarith
    linarith [mul_nonneg (hg a).1 hh,h a b ha hs]
  · have hh : 0 ≤ b+3*a := by linarith
    linarith [mul_nonneg (hg b).1 hh,h b a hb (by linarith)]

/-- For a fixed pair, the chargeable quotient set is the disjoint union of
the two parts. No multiplicity is required on their common projected axis. -/
theorem charged_slot_union {A B : Finset ℕ} {N Y : ℕ} {t : Finset ℕ}
    (params : ∀ x ∈ A ∪ B, 0 < x ∧ N*N ≤ x ∧
      t ∈ shortQuintetPairs (sharpFrontierSources N x) N)
    (high : ∀ x ∈ A, ∀ p ∈ x.primeFactors, Y < p)
    (extra : ∀ y ∈ B, ∃ p ∈ y.primeFactors, p ≤ Y) :
    let slot := fun x => x / (∏ p ∈ t, p)
    (A.image slot ∪ B.image slot).card = A.card + B.card := by
  intro slot
  have inv (x : ℕ) (hx : x ∈ A ∪ B) : (∏ p ∈ t, p) * slot x = x := by
    obtain ⟨hp,hs,ht⟩ := params x hx
    exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero
      (sharp_short_pair_quotient_lift hp hs ht).1)
  have inj (T : Finset ℕ) (h : T ⊆ A ∪ B) : (T.image slot).card = T.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    exact (inv x (h hx)).symm.trans
      ((congrArg (fun i => (∏ p ∈ t, p) * i) he).trans (inv y (h hy)))
  have hd : Disjoint (A.image slot) (B.image slot) := by
    apply Finset.disjoint_left.mpr
    intro v ha hb
    obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,ey⟩ := Finset.mem_image.mp hb
    obtain ⟨px,nx,tx⟩ := params x (Finset.mem_union_left _ hx)
    obtain ⟨py,ny,ty⟩ := params y (Finset.mem_union_right _ hy)
    exact charged_pair_quotient_separation px py nx ny tx ty (high x hx) (extra y hy)
      (ex.trans ey.symm)
  rw [Finset.card_union_of_disjoint hd,inj A Finset.subset_union_left,
    inj B Finset.subset_union_right]


end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
