module

public import Topologies.Domains.NaturalNumbers

set_option autoImplicit false

namespace ExactFlickerTheorem.Topologies.PureBaseN

@[expose] public section

/-- **`ScaleInvariantProcession` (`#9` in 5UP Registry, Exact Dyadic Shell Geometry):**
    `Y = ilog2Exec N = ⌊log_2 N⌋`, `Z = N - 2^Y` (`0` for `N = 0`). -/
def scaleInvariantY (N : ℕ) : ℕ := Domains.NaturalNumbers.ilog2Exec N
def scaleInvariantZ (N : ℕ) : ℕ := if N == 0 then 0 else N - 2 ^ scaleInvariantY N
def scaleInvariantProcessionChart (N : ℕ) : ℕ × ℕ × ℕ :=
  (N, scaleInvariantY N, scaleInvariantZ N)

/-- Exact dyadic shell `[2^k, 2^{k+1})`. -/
def dyadicShellFinset (k : ℕ) : Finset ℕ := Finset.Ico (2 ^ k) (2 ^ (k + 1))

/-- Canonical Base-`B` Affine-Scale Relation `N = M * B^e + C` (`1 < B`, `0 < M`, `0 < e`, `C < B`, `¬ B ∣ M`). -/
def affineValue (B M e C : ℕ) : ℕ := M * B ^ e + C

def AffineScaleRel (N B e M C : ℕ) : Prop :=
  1 < B ∧ 0 < M ∧ 0 < e ∧ C < B ∧ ¬ (B ∣ M) ∧ N = affineValue B M e C

def affineOffset (B N : ℕ) : ℕ := N % B
def affineCarrier (B N : ℕ) : ℕ := N - affineOffset B N

/-- Recursive Quotient Procession `Q_k(B, N) = ⌊N / B^k⌋` and step residual `R_k(B, N) = Q_k % B`. -/
def quotientIter (B : ℕ) : ℕ → ℕ → ℕ
  | 0, N => N
  | k + 1, N => quotientIter B k N / B

def quotientResidual (B k N : ℕ) : ℕ := quotientIter B k N % B

/-- Exact scale depth from iterated zero residuals (`ScaleDepthFromQuotients.lean`). -/
def HasExactScaleDepth (B N e : ℕ) : Prop :=
  (∀ k < e, quotientResidual B k N = 0) ∧ quotientResidual B e N ≠ 0

/-- **Linear Difference-of-Squares Wave Sums (`SquareOnsetWaveSumBridge_v1`, `GUARD-33`):**
    Built directly over `#001`'s 3-argument `Domains.NaturalNumbers.sumFromTo` with zero polynomial expansion. -/
def interiorGapSum (A B : ℕ) : ℕ :=
  Domains.NaturalNumbers.sumFromTo (fun k => k) (A + 1) (B - (A + 1))

def trapezoidWaveSum (A B : ℕ) : ℕ :=
  if A < B then (A + B) + 2 * interiorGapSum A B else 0

theorem scaleInvariantProcession_reconstruct {N : ℕ} (hN : 1 ≤ N) :
    2 ^ scaleInvariantY N + scaleInvariantZ N = N ∧
    scaleInvariantZ N < 2 ^ scaleInvariantY N ∧
    N ∈ dyadicShellFinset (scaleInvariantY N) := by
  obtain ⟨hlo, hhi⟩ := Domains.NaturalNumbers.ilog2Exec_spec hN
  unfold scaleInvariantY scaleInvariantZ dyadicShellFinset
  have hn0 : (N == 0) = false := beq_false_of_ne (by linarith)
  rw [hn0]
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_Ico]
  have hp : 2 ^ (Domains.NaturalNumbers.ilog2Exec N + 1) =
      2 ^ Domains.NaturalNumbers.ilog2Exec N + 2 ^ Domains.NaturalNumbers.ilog2Exec N := by ring
  refine ⟨Nat.add_sub_of_le hlo, ?_, hlo, hhi⟩
  exact Nat.sub_lt_left_of_lt_add hlo (hp ▸ hhi)

theorem affineScaleRel_offset_and_carrier {N B e M C : ℕ} (h : AffineScaleRel N B e M C) :
    affineOffset B N = C ∧ affineCarrier B N = M * B ^ e := by
  obtain ⟨_, _, he, hCB, _, rfl⟩ := h
  unfold affineCarrier affineOffset affineValue
  have hdvd : B ∣ M * B ^ e :=
    dvd_mul_of_dvd_right (dvd_pow_self B (Nat.ne_of_gt he)) M
  obtain ⟨k, hk⟩ := hdvd
  have hmod : (M * B ^ e + C) % B = C := by
    rw [hk, mul_comm B k, Nat.add_comm (k * B) C, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hCB]
  rw [hmod]
  exact ⟨rfl, Nat.add_sub_cancel _ C⟩

theorem quotientIter_eq_div_pow (B k N : ℕ) :
    quotientIter B k N = N / (B ^ k) := by
  induction k with
  | zero => simp [quotientIter]
  | succ k ih =>
    unfold quotientIter
    rw [ih, Nat.div_div_eq_div_mul, pow_succ]

private theorem zeroResidualPrefix_iff_pow_dvd {B N m : ℕ} (hB : 1 < B) :
    (∀ k < m, quotientResidual B k N = 0) ↔ B ^ m ∣ N := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit :
        (∀ k < m + 1, quotientResidual B k N = 0) ↔
          (∀ k < m, quotientResidual B k N = 0) ∧ quotientResidual B m N = 0 := by
      constructor
      · intro hall
        exact ⟨fun k hk => hall k (Nat.lt_succ_of_lt hk), hall m (Nat.lt_succ_self m)⟩
      · rintro ⟨hprev, hlast⟩ k hk
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · exact hprev k hlt
        · exact hlast
    rw [hsplit, ih]
    unfold quotientResidual
    rw [quotientIter_eq_div_pow, ← Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨⟨q, rfl⟩, hdvd_q⟩
      have hpos : 0 < B ^ m := pow_pos (by linarith) m
      rw [Nat.mul_div_cancel_left q hpos] at hdvd_q
      obtain ⟨u, rfl⟩ := hdvd_q
      refine ⟨u, ?_⟩
      ring
    · rintro ⟨u, hNu⟩
      have h1 : B ^ m ∣ N := ⟨B * u, by rw [hNu]; ring⟩
      refine ⟨h1, ?_⟩
      have hpos : 0 < B ^ m := pow_pos (by linarith) m
      have hN_eq : N = B ^ m * (B * u) := by rw [hNu]; ring
      rw [hN_eq, Nat.mul_div_cancel_left (B * u) hpos]
      exact dvd_mul_right B u

theorem hasExactScaleDepth_iff_pow_dvd {B N e : ℕ} (hB : 1 < B) (_hN : 1 ≤ N) :
    HasExactScaleDepth B N e ↔ B ^ e ∣ N ∧ ¬ (B ^ (e + 1) ∣ N) := by
  unfold HasExactScaleDepth
  have h1 := zeroResidualPrefix_iff_pow_dvd (N := N) (m := e) hB
  have h2 := zeroResidualPrefix_iff_pow_dvd (N := N) (m := e + 1) hB
  constructor
  · rintro ⟨hpre, hne⟩
    refine ⟨h1.mp hpre, ?_⟩
    intro hdvd_succ
    have hall := h2.mpr hdvd_succ
    exact hne (hall e (Nat.lt_succ_self e))
  · rintro ⟨hdvd, hnot_succ⟩
    have hpre := h1.mpr hdvd
    refine ⟨hpre, ?_⟩
    intro he0
    apply hnot_succ
    apply h2.mp
    intro k hk
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
    · exact hpre k hlt
    · exact he0

theorem sq_succ (n : ℕ) : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
  ring

private theorem sq_add_two_mul_sumFromTo (A g : ℕ) :
    A * A + 2 * Domains.NaturalNumbers.sumFromTo (fun k => k) A (g + 1) =
      (A + g) * (A + g) + (A + (A + g)) := by
  induction g with
  | zero =>
    simp only [Domains.NaturalNumbers.sumFromTo]
    ring
  | succ g ih =>
    rw [Domains.NaturalNumbers.sumFromTo_succ]
    have hstep : (A + (g + 1)) * (A + (g + 1)) = (A + g) * (A + g) + 2 * (A + g) + 1 := by
      ring
    linarith

theorem diff_sq_eq_two_mul_sumFromTo_sub {A B : ℕ} (hle : A ≤ B) :
    B * B - A * A =
      2 * Domains.NaturalNumbers.sumFromTo (fun k => k) A (B - A + 1) - (A + B) := by
  set g := B - A
  have hB : B = A + g := (Nat.add_sub_of_le hle).symm
  rw [hB]
  have hsum := sq_add_two_mul_sumFromTo A g
  have h1 : (A + g) * (A + g) - A * A + A * A = (A + g) * (A + g) :=
    Nat.sub_add_cancel (Nat.mul_le_mul (Nat.le_add_right A g) (Nat.le_add_right A g))
  have h2_le : A + (A + g) ≤ 2 * Domains.NaturalNumbers.sumFromTo (fun k => k) A (g + 1) := by
    have hsq_le : A * A ≤ (A + g) * (A + g) :=
      Nat.mul_le_mul (Nat.le_add_right A g) (Nat.le_add_right A g)
    linarith
  have hsub2 :
      2 * Domains.NaturalNumbers.sumFromTo (fun k => k) A (g + 1) - (A + (A + g)) +
        (A + (A + g)) =
        2 * Domains.NaturalNumbers.sumFromTo (fun k => k) A (g + 1) :=
    Nat.sub_add_cancel h2_le
  linarith

private theorem sumFromTo_split_first (f : ℕ → ℕ) (a len : ℕ) :
    Domains.NaturalNumbers.sumFromTo f a (len + 1) =
      f a + Domains.NaturalNumbers.sumFromTo f (a + 1) len := by
  induction len with
  | zero =>
    simp [Domains.NaturalNumbers.sumFromTo]
  | succ len ih =>
    rw [Domains.NaturalNumbers.sumFromTo_succ, ih, Domains.NaturalNumbers.sumFromTo_succ]
    have ha : a + (len + 1) = a + 1 + len := by ring
    rw [ha]
    ring

theorem diff_sq_eq_endpoints_add_two_mul_interiorGapSum {A B : ℕ} (hlt : A < B) :
    B * B - A * A = (A + B) + 2 * interiorGapSum A B ∧
    B * B - A * A = trapezoidWaveSum A B := by
  set d := B - (A + 1)
  have hB : B = A + 1 + d := (Nat.add_sub_of_le (Nat.succ_le_of_lt hlt)).symm
  have hsum := sq_add_two_mul_sumFromTo A (d + 1)
  have hsplit1 :
      Domains.NaturalNumbers.sumFromTo (fun k => k) A (d + 1 + 1) =
        A + Domains.NaturalNumbers.sumFromTo (fun k => k) (A + 1) (d + 1) :=
    sumFromTo_split_first (fun k => k) A (d + 1)
  have hsplit2 :
      Domains.NaturalNumbers.sumFromTo (fun k => k) (A + 1) (d + 1) =
        Domains.NaturalNumbers.sumFromTo (fun k => k) (A + 1) d + (A + 1 + d) :=
    Domains.NaturalNumbers.sumFromTo_succ (fun k => k) (A + 1) d
  have hAd : A + (d + 1) = B := by linarith
  rw [hAd] at hsum
  have hint : interiorGapSum A B = Domains.NaturalNumbers.sumFromTo (fun k => k) (A + 1) d := rfl
  have hsq_le : A * A ≤ B * B := Nat.mul_le_mul (Nat.le_of_lt hlt) (Nat.le_of_lt hlt)
  have hsub : B * B - A * A + A * A = B * B := Nat.sub_add_cancel hsq_le
  have hmain : B * B - A * A = (A + B) + 2 * interiorGapSum A B := by
    rw [hint]
    linarith
  refine ⟨hmain, ?_⟩
  unfold trapezoidWaveSum
  simp only [hlt, ↓reduceIte]
  exact hmain

end

end ExactFlickerTheorem.Topologies.PureBaseN
