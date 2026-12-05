module

public import PhaseThreeGeodeFaces

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT

set_option autoImplicit false
@[expose] public section

/-- The two quotient coordinates share one physical CRT address. -/
theorem coprime_residue_fiber (H T a b : ℕ) (coprime : H.Coprime T) :
    ∃ j : ℕ, j % H = a % H ∧ j % T = b % T := by
  let j := Nat.chineseRemainder coprime a b
  exact ⟨j, j.property.1, j.property.2⟩

/-- A conditional face is affine between its first and last physical copies. -/
theorem affine_residue_face_extrema (phase slope lo hi t : ℤ)
    (lower : lo ≤ t) (upper : t ≤ hi) :
    min (phase-slope*lo) (phase-slope*hi) ≤ phase-slope*t ∧
      phase-slope*t ≤ max (phase-slope*lo) (phase-slope*hi) := by
  rcases le_total 0 slope with pos | neg
  · have a : phase-slope*hi ≤ phase-slope*t := by nlinarith
    have b : phase-slope*t ≤ phase-slope*lo := by nlinarith
    exact ⟨(min_le_right _ _).trans a,b.trans (le_max_left _ _)⟩
  · have a : phase-slope*lo ≤ phase-slope*t := by nlinarith
    have b : phase-slope*t ≤ phase-slope*hi := by nlinarith
    exact ⟨(min_le_left _ _).trans a,b.trans (le_max_right _ _)⟩

/-- Keep a shared residue until after summing its component faces. -/
theorem shared_residue_face_gluing {α ι : Type*} (R : Finset α) (hR : R.Nonempty)
    (I : Finset ι) (f : ι → α → ℤ) :
    (∑ i ∈ I, R.inf' hR (f i)) ≤
      R.inf' hR (fun j => ∑ i ∈ I, f i j) := by
  apply Finset.le_inf' hR
  intro j hj
  apply Finset.sum_le_sum
  intro i _
  exact Finset.inf'_le (f i) hj

/-- This finite face has incompatible individual minimizing residues. -/
def incompatibleFace (target : ℕ) (j : ℕ) : ℤ :=
  if j % 13 = target then 0 else 1

theorem residue13_nonempty : (Finset.range 13).Nonempty := by
  exact ⟨0, by simp⟩

theorem individual_face_zero {k : ℕ} (hk : k < 13) :
    (Finset.range 13).inf' residue13_nonempty (incompatibleFace k) = 0 := by
  apply le_antisymm
  · calc
      _ ≤ incompatibleFace k k := Finset.inf'_le (incompatibleFace k) (Finset.mem_range.mpr hk)
      _ = 0 := by simp [incompatibleFace, Nat.mod_eq_of_lt hk]
  · apply Finset.le_inf' residue13_nonempty
    intro j _
    unfold incompatibleFace
    split <;> norm_num

theorem three_component_strict_gain :
    let R := Finset.range 13
    (R.inf' residue13_nonempty (fun j => incompatibleFace 1 j +
        incompatibleFace 2 j + incompatibleFace 6 j)) = 2 ∧
      (R.inf' residue13_nonempty (incompatibleFace 1)) +
      (R.inf' residue13_nonempty (incompatibleFace 2)) +
      (R.inf' residue13_nonempty (incompatibleFace 6)) = 0 := by
  dsimp only
  constructor
  · apply le_antisymm
    · calc
        _ ≤ incompatibleFace 1 1 + incompatibleFace 2 1 + incompatibleFace 6 1 :=
          Finset.inf'_le _ (show 1 ∈ Finset.range 13 by simp)
        _ = 2 := by norm_num [incompatibleFace]
    · apply Finset.le_inf' residue13_nonempty
      intro j hj
      have bound : j < 13 := Finset.mem_range.mp hj
      interval_cases j <;> norm_num [incompatibleFace] at *
  · simp [individual_face_zero]

/-- The existing rational prefix-price dual accepts a face joined on the
actual physical residue as its signed cell cost. -/
theorem joint_prefix_glued_face_dual {α : Type*} (R : Finset α) (hR : R.Nonempty)
    (components : ℕ → α → ℚ)
    (mass price capacity lower upper : ℕ → ℚ) (n : ℕ)
    (last : price n = 0)
    (cell : ∀ i < n, 0 ≤ mass i ∧ mass i ≤ capacity i)
    (limits : ∀ i < n, lower i ≤ cellPrefix mass i ∧ cellPrefix mass i ≤ upper i) :
    (∑ i ∈ Finset.range n,
      (min 0 ((R.inf' hR (components i))-price i)*capacity i +
        min ((price i-price (i+1))*lower i)
            ((price i-price (i+1))*upper i))) ≤
      ∑ i ∈ Finset.range n, (R.inf' hR (components i))*mass i := by
  exact joint_prefix_capacity_dual_lower mass
    (fun i => R.inf' hR (components i)) price capacity lower upper n last cell limits

/-- The density-two capacity makes every physical density differ from the
unit background by at most one. -/
theorem density_two_centered {f : ℚ} (lo : 0 ≤ f) (hi : f ≤ 2) :
    |f-1| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith

/-- Midpoint centering of a finite factorial crest tail. Each `frac d`
lies on its actual rational `d`-grid; the balanced divisor mass removes
the inverse-`d` center exactly. -/
theorem midpoint_centered_tail_bound (D : Finset ℕ) (b frac inv : ℕ → ℚ)
    (balanced : ∑ d ∈ D, b d*inv d = 0)
    (grid : ∀ d ∈ D, 0 ≤ inv d ∧ 0 ≤ frac d ∧ frac d ≤ 1-inv d) :
    |1+∑ d ∈ D, b d*frac d| ≤
      |1+(1/2:ℚ)*(∑ d ∈ D, b d)| +
        (1/2:ℚ)*(∑ d ∈ D, |b d|) := by
  let delta := fun d : ℕ => frac d - (1-inv d)/2
  have hdelta : ∀ d ∈ D, |delta d| ≤ (1/2:ℚ) := by
    intro d hd
    have hgrid := grid d hd
    rw [abs_le]
    constructor <;> dsimp [delta] <;> linarith [hgrid.1, hgrid.2.1, hgrid.2.2]
  have identity : 1+∑ d ∈ D, b d*frac d =
      (1+(1/2:ℚ)*(∑ d ∈ D, b d))+
        ∑ d ∈ D, b d*delta d := by
    have hterm : ∀ d ∈ D, b d*frac d =
        (1/2:ℚ)*b d + b d*delta d - (1/2:ℚ)*(b d*inv d) := by
      intro d hd
      dsimp [delta]
      ring
    calc
      1+∑ d ∈ D, b d*frac d =
          1+∑ d ∈ D, ((1/2:ℚ)*b d+b d*delta d-(1/2:ℚ)*(b d*inv d)) := by
            congr 1
            exact Finset.sum_congr rfl hterm
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [balanced]
        ring
  rw [identity]
  have hsum : |∑ d ∈ D, b d*delta d| ≤
      (1/2:ℚ)*(∑ d ∈ D, |b d|) := by
    calc
      _ ≤ ∑ d ∈ D, |b d*delta d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ D, (1/2:ℚ)*|b d| := by
        apply Finset.sum_le_sum
        intro d hd
        rw [abs_mul]
        have hm := mul_le_mul_of_nonneg_left (hdelta d hd) (abs_nonneg (b d))
        linarith
      _ = _ := by rw [← Finset.mul_sum]
  have tri := abs_add_le (1+(1/2:ℚ)*(∑ d ∈ D, b d))
    (∑ d ∈ D, b d*delta d)
  linarith

/-- A finite physical-cell version of the centered residual receiver. The
weights may be exact quotient-cell lengths, so no limiting assumption enters
this theorem. -/
theorem density_two_finite_residual {α : Type*} (C : Finset α)
    (r f weight : α → ℚ) (bounded : ∀ t ∈ C, 0 ≤ f t ∧ f t ≤ 2)
    (nonneg : ∀ t ∈ C, 0 ≤ weight t) :
    |∑ t ∈ C, r t * (f t-1) * weight t| ≤
      ∑ t ∈ C, |r t| * weight t := by
  calc
    |∑ t ∈ C, r t * (f t-1) * weight t| ≤
        ∑ t ∈ C, |r t * (f t-1) * weight t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ C, |r t| * weight t := by
      apply Finset.sum_le_sum
      intro t ht
      have hf := density_two_centered (bounded t ht).1 (bounded t ht).2
      rw [abs_mul, abs_mul, abs_of_nonneg (nonneg t ht)]
      have hprod := mul_le_mul_of_nonneg_left hf (abs_nonneg (r t))
      have hweighted := mul_le_mul_of_nonneg_right hprod (nonneg t ht)
      nlinarith

/-- Algebraic endpoint contraction associated with the same residual norm.
An independent bound `e` on that norm gives both block endpoints. -/
theorem density_two_block_endpoints (lam e y : ℚ)
    (error : |y-(lam-1)| ≤ (lam+1)*e) :
    (lam-1)-(lam+1)*e ≤ y ∧ y ≤ (lam-1)+(lam+1)*e := by
  rw [abs_le] at error
  constructor <;> linarith

theorem density_two_native_debit_identity (lam e η : ℚ) :
    ((lam-1)-(lam+1)*e)-η*((lam-1)+(lam+1)*e) =
      (1-η)*(lam-1)-(1+η)*(lam+1)*e := by ring

/-- The shell-fraction receivers are exact rational implications once the
block numerator and the per-shell cap have been supplied. -/
theorem density_two_shell_fraction_receiver {L κ c fraction : ℚ}
    (hc : 1<c) (hk : κ<8)
    (mass : L-κ*(c*c-1)/2 ≤ fraction*(8-κ)*c*(c-1)) :
    (L-κ*(c*c-1)/2)/((8-κ)*c*(c-1)) ≤ fraction := by
  have den : 0 < (8-κ)*c*(c-1) := by positivity
  exact (div_le_iff₀ den).mpr (by nlinarith [mass])

theorem density_two_native_fraction_receiver {L U η c fraction : ℚ}
    (hc : 1<c)
    (mass : L-η*U ≤ fraction*8*c*(c-1)) :
    (L-η*U)/(8*c*(c-1)) ≤ fraction := by
  have den : 0 < (8:ℚ)*c*(c-1) := by positivity
  exact (div_le_iff₀ den).mpr (by nlinarith [mass])

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT
