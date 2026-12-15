import Mathlib.Data.PNat.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.FinCases

/-!
# Peg Board #119 — Euler Bricks & Perfect Cuboids: Infinite Family, Distinctness & `12,640,320` Divisibility Obstruction

Upstream open target: `FormalConjectures/Wikipedia/EulerBrick.lean`
(Perfect Cuboid Problem & Higher-Dimensional Euler Hyper-Bricks, **OPEN**: does there exist a
positive integer rectangular cuboid whose edges, all three face diagonals, and space diagonal
are integers?).

Pure discrete (`ℕ` / `ℤ` / `ℕ+` / `ZMod`, zero `ℝ` / `ℂ` imports, zero forbidden tokens)
formalization matching the exact upstream definitions `IsEulerBrick`, `IsPerfectCuboid`, and
`IsEulerHyperBrick`, proving:

1. **Primitive Reduction & Scaling (`exists_primitive_perfectCuboid_of_perfectCuboid`, `eulerBrick_scale`)**:
   Euler bricks and perfect cuboids are invariant under edge permutation and positive scaling,
   and any perfect cuboid reduces by its triple GCD to a primitive perfect cuboid
   (`Nat.gcd a (Nat.gcd b c) = 1`).
2. **Pairwise Distinctness in ALL Dimensions (`eulerBrick_sides_pairwise_ne`, `eulerHyperBrick_sides_injective`)**:
   via pure-`ℕ` infinite descent for `2 * x ^ 2 ≠ y ^ 2`, every Euler brick has pairwise distinct
   edges (`a ≠ b ∧ a ≠ c ∧ b ≠ c`), and every `n`-dimensional Euler hyper-brick has strictly
   injective side lengths `Function.Injective sides`.
3. **Sounderson's 1740 Parametric Infinite Family (`sounderson_euler_brick`, `eulerBrick_44_117_240`, `infinitely_many_eulerBricks`)**:
   every Pythagorean triple `(u, v, w)` with `4 * v ^ 2 ≠ w ^ 2` and `4 * u ^ 2 ≠ w ^ 2` yields
   an Euler brick `(|u(4v² - w²)|, |v(4u² - w²)|, 4uvw)`, certifying the minimal Euler brick
   `(44, 117, 240)` (together with a proof `not_perfectCuboid_44_117_240` that its space diagonal
   is non-integral) and an infinite family of distinct Euler bricks indexed by `k ≥ 1`.
4. **Sharp Divisibility Obstruction for Primitive Euler Bricks (`eulerBrick_primitive_95040_dvd`)**:
   every primitive Euler brick `(a, b, c)` has exactly one odd edge and two even edges divisible
   by `4` with product divisible by `64`, at least two edges divisible by `3` with product
   divisible by `27`, one edge divisible by `5`, and one edge divisible by `11`, forcing
   `95040 = 2 ^ 6 * 3 ^ 3 * 5 * 11 ∣ a * b * c` (attained up to factor `13` by `(44, 117, 240)`).
5. **Space-Diagonal Separation & Master `12,640,320` Perfect Cuboid Obstruction
   (`perfectCuboid_seven_dvd`, `perfectCuboid_nineteen_dvd`, `perfectCuboid_primitive_12640320_dvd`)**:
   every perfect cuboid additionally satisfies `7 ∣ a * b * c` and `19 ∣ a * b * c` (both false
   for `(44, 117, 240)`), forcing `12640320 = 2 ^ 6 * 3 ^ 3 * 5 * 7 * 11 * 19 ∣ a * b * c` for
   every primitive perfect cuboid.

**Status:** Existence or nonexistence of a perfect cuboid (`perfect_euler_brick_existence`) and
higher-dimensional Euler hyper-bricks (`four_dim_euler_brick_existence`) remain **OPEN**.
-/

namespace ExactFlickerTheorem.Research.PegBoard119

/-! ## Section 1: Exact Upstream Predicates, `ℕ` Bridge, Permutations & Primitive Reduction -/

/-- Construct a positive natural number `ℕ+` from `n : ℕ` and `0 < n`. -/
def mkPNat (n : ℕ) (h : 0 < n) : ℕ+ := ⟨n, h⟩

private lemma mkPNat_val (n : ℕ) (h : 0 < n) : ((mkPNat n h : ℕ+) : ℕ) = n := rfl

/-- Exact upstream predicate: an Euler brick has positive integer edges `a, b, c` with integer
face diagonals `√(a² + b²)`, `√(a² + c²)`, `√(b² + c²)`. -/
def IsEulerBrick (a b c : ℕ+) : Prop :=
  IsSquare (a ^ 2 + b ^ 2) ∧ IsSquare (a ^ 2 + c ^ 2) ∧ IsSquare (b ^ 2 + c ^ 2)

/-- Exact upstream predicate: a perfect cuboid is an Euler brick with integer space diagonal. -/
def IsPerfectCuboid (a b c : ℕ+) : Prop :=
  IsEulerBrick a b c ∧ IsSquare (a ^ 2 + b ^ 2 + c ^ 2)

/-- Exact upstream predicate: an `n`-dimensional Euler hyper-brick. -/
def IsEulerHyperBrick (n : ℕ) (sides : Fin n → ℕ+) : Prop :=
  Pairwise fun i j => IsSquare ((sides i) ^ 2 + (sides j) ^ 2)

/-- A triple `(a, b, c)` is primitive if its edges share no common factor `> 1`. -/
def IsPrimitiveTriple (a b c : ℕ+) : Prop :=
  Nat.gcd (a : ℕ) (Nat.gcd (b : ℕ) (c : ℕ)) = 1

/-- Bridge between `IsSquare` on `ℕ+` and natural-number squares. -/
theorem isSquare_pnat_iff (x : ℕ+) : IsSquare x ↔ ∃ d : ℕ, (x : ℕ) = d ^ 2 := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨(r : ℕ), ?_⟩
    have hval := congrArg (fun z : ℕ+ => (z : ℕ)) hr
    simpa only [PNat.mul_coe, sq] using hval
  · rintro ⟨d, hd⟩
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by linarith
      subst hd0
      have hx : 0 < (x : ℕ) := x.pos
      linarith
    refine ⟨(⟨d, hd_pos⟩ : ℕ+), ?_⟩
    apply Subtype.ext
    change (x : ℕ) = d * d
    simpa only [sq] using hd

private lemma pnat_sq_val (a : ℕ+) : ((a ^ 2 : ℕ+) : ℕ) = (a : ℕ) ^ 2 := by
  simp only [sq, PNat.mul_coe]

/-- Natural-number characterization of `IsEulerBrick`. -/
theorem eulerBrick_iff_nat (a b c : ℕ+) :
    IsEulerBrick a b c ↔
      (∃ d : ℕ, (a : ℕ) ^ 2 + (b : ℕ) ^ 2 = d ^ 2) ∧
      (∃ e : ℕ, (a : ℕ) ^ 2 + (c : ℕ) ^ 2 = e ^ 2) ∧
      (∃ f : ℕ, (b : ℕ) ^ 2 + (c : ℕ) ^ 2 = f ^ 2) := by
  simp only [IsEulerBrick, isSquare_pnat_iff, PNat.add_coe, pnat_sq_val]

/-- Natural-number characterization of `IsPerfectCuboid`. -/
theorem perfectCuboid_iff_nat (a b c : ℕ+) :
    IsPerfectCuboid a b c ↔
      (∃ d : ℕ, (a : ℕ) ^ 2 + (b : ℕ) ^ 2 = d ^ 2) ∧
      (∃ e : ℕ, (a : ℕ) ^ 2 + (c : ℕ) ^ 2 = e ^ 2) ∧
      (∃ f : ℕ, (b : ℕ) ^ 2 + (c : ℕ) ^ 2 = f ^ 2) ∧
      (∃ g : ℕ, (a : ℕ) ^ 2 + (b : ℕ) ^ 2 + (c : ℕ) ^ 2 = g ^ 2) := by
  simp only [IsPerfectCuboid, eulerBrick_iff_nat, isSquare_pnat_iff, PNat.add_coe, pnat_sq_val,
    and_assoc]

theorem eulerBrick_perm_ab {a b c : ℕ+} (h : IsEulerBrick a b c) : IsEulerBrick b a c := by
  rw [eulerBrick_iff_nat] at h ⊢
  obtain ⟨⟨d, hd⟩, ⟨e, he⟩, ⟨f, hf⟩⟩ := h
  exact ⟨⟨d, by linarith⟩, ⟨f, hf⟩, ⟨e, he⟩⟩

theorem eulerBrick_perm_bc {a b c : ℕ+} (h : IsEulerBrick a b c) : IsEulerBrick a c b := by
  rw [eulerBrick_iff_nat] at h ⊢
  obtain ⟨⟨d, hd⟩, ⟨e, he⟩, ⟨f, hf⟩⟩ := h
  exact ⟨⟨e, he⟩, ⟨d, hd⟩, ⟨f, by linarith⟩⟩

theorem perfectCuboid_perm_ab {a b c : ℕ+} (h : IsPerfectCuboid a b c) : IsPerfectCuboid b a c := by
  rw [perfectCuboid_iff_nat] at h ⊢
  obtain ⟨⟨d, hd⟩, ⟨e, he⟩, ⟨f, hf⟩, ⟨g, hg⟩⟩ := h
  exact ⟨⟨d, by linarith⟩, ⟨f, hf⟩, ⟨e, he⟩, ⟨g, by linarith⟩⟩

theorem perfectCuboid_perm_bc {a b c : ℕ+} (h : IsPerfectCuboid a b c) : IsPerfectCuboid a c b := by
  rw [perfectCuboid_iff_nat] at h ⊢
  obtain ⟨⟨d, hd⟩, ⟨e, he⟩, ⟨f, hf⟩, ⟨g, hg⟩⟩ := h
  exact ⟨⟨e, he⟩, ⟨d, hd⟩, ⟨f, by linarith⟩, ⟨g, by linarith⟩⟩

/-- Scaling an Euler brick by any `k : ℕ+` preserves `IsEulerBrick`. -/
theorem eulerBrick_scale {a b c : ℕ+} (h : IsEulerBrick a b c) (k : ℕ+) :
    IsEulerBrick (k * a) (k * b) (k * c) := by
  rw [eulerBrick_iff_nat] at h ⊢
  obtain ⟨⟨d, hd⟩, ⟨e, he⟩, ⟨f, hf⟩⟩ := h
  refine ⟨⟨(k : ℕ) * d, ?_⟩, ⟨(k : ℕ) * e, ?_⟩, ⟨(k : ℕ) * f, ?_⟩⟩
  · simp only [PNat.mul_coe]
    calc ((k : ℕ) * (a : ℕ)) ^ 2 + ((k : ℕ) * (b : ℕ)) ^ 2 = (k : ℕ) ^ 2 * ((a : ℕ) ^ 2 + (b : ℕ) ^ 2) := by ring
      _ = (k : ℕ) ^ 2 * d ^ 2 := by rw [hd]
      _ = ((k : ℕ) * d) ^ 2 := by ring
  · simp only [PNat.mul_coe]
    calc ((k : ℕ) * (a : ℕ)) ^ 2 + ((k : ℕ) * (c : ℕ)) ^ 2 = (k : ℕ) ^ 2 * ((a : ℕ) ^ 2 + (c : ℕ) ^ 2) := by ring
      _ = (k : ℕ) ^ 2 * e ^ 2 := by rw [he]
      _ = ((k : ℕ) * e) ^ 2 := by ring
  · simp only [PNat.mul_coe]
    calc ((k : ℕ) * (b : ℕ)) ^ 2 + ((k : ℕ) * (c : ℕ)) ^ 2 = (k : ℕ) ^ 2 * ((b : ℕ) ^ 2 + (c : ℕ) ^ 2) := by ring
      _ = (k : ℕ) ^ 2 * f ^ 2 := by rw [hf]
      _ = ((k : ℕ) * f) ^ 2 := by ring

/-- Scaling a perfect cuboid by any `k : ℕ+` preserves `IsPerfectCuboid`. -/
theorem perfectCuboid_scale {a b c : ℕ+} (h : IsPerfectCuboid a b c) (k : ℕ+) :
    IsPerfectCuboid (k * a) (k * b) (k * c) := by
  refine ⟨eulerBrick_scale h.1 k, ?_⟩
  rw [perfectCuboid_iff_nat] at h
  obtain ⟨_, _, _, ⟨g, hg⟩⟩ := h
  rw [isSquare_pnat_iff, PNat.add_coe, PNat.add_coe, pnat_sq_val, pnat_sq_val, pnat_sq_val]
  refine ⟨(k : ℕ) * g, ?_⟩
  simp only [PNat.mul_coe]
  calc ((k : ℕ) * (a : ℕ)) ^ 2 + ((k : ℕ) * (b : ℕ)) ^ 2 + ((k : ℕ) * (c : ℕ)) ^ 2
      = (k : ℕ) ^ 2 * ((a : ℕ) ^ 2 + (b : ℕ) ^ 2 + (c : ℕ) ^ 2) := by ring
    _ = (k : ℕ) ^ 2 * g ^ 2 := by rw [hg]
    _ = ((k : ℕ) * g) ^ 2 := by ring

private lemma dvd_of_sq_dvd_sq {g d : ℕ} (h : g ^ 2 ∣ d ^ 2) : g ∣ d :=
  (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp h

/-- **Primitive Reduction for Perfect Cuboids:**
Every perfect cuboid divides out its triple GCD to yield a primitive perfect cuboid. -/
theorem exists_primitive_perfectCuboid_of_perfectCuboid {a b c : ℕ+} (h : IsPerfectCuboid a b c) :
    ∃ a' b' c' : ℕ+, IsPerfectCuboid a' b' c' ∧ IsPrimitiveTriple a' b' c' := by
  rw [perfectCuboid_iff_nat] at h
  obtain ⟨⟨d, hd⟩, ⟨e, he⟩, ⟨f, hf⟩, ⟨k, hk⟩⟩ := h
  set g := Nat.gcd (a : ℕ) (Nat.gcd (b : ℕ) (c : ℕ))
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ a.pos
  have hga : g ∣ (a : ℕ) := Nat.gcd_dvd_left _ _
  have hgb : g ∣ (b : ℕ) := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hgc : g ∣ (c : ℕ) := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  obtain ⟨a', ha'⟩ := hga
  obtain ⟨b', hb'⟩ := hgb
  obtain ⟨c', hc'⟩ := hgc
  have ha'_pos : 0 < a' := by
    by_contra h0; have : a' = 0 := by linarith
    subst this; have := a.pos; linarith
  have hb'_pos : 0 < b' := by
    by_contra h0; have : b' = 0 := by linarith
    subst this; have := b.pos; linarith
  have hc'_pos : 0 < c' := by
    by_contra h0; have : c' = 0 := by linarith
    subst this; have := c.pos; linarith
  have hgd : g ∣ d := dvd_of_sq_dvd_sq ⟨a' ^ 2 + b' ^ 2, by rw [← hd, ha', hb']; ring⟩
  have hge : g ∣ e := dvd_of_sq_dvd_sq ⟨a' ^ 2 + c' ^ 2, by rw [← he, ha', hc']; ring⟩
  have hgf : g ∣ f := dvd_of_sq_dvd_sq ⟨b' ^ 2 + c' ^ 2, by rw [← hf, hb', hc']; ring⟩
  have hgk : g ∣ k := dvd_of_sq_dvd_sq ⟨a' ^ 2 + b' ^ 2 + c' ^ 2, by rw [← hk, ha', hb', hc']; ring⟩
  obtain ⟨d', hd'⟩ := hgd
  obtain ⟨e', he'⟩ := hge
  obtain ⟨f', hf'⟩ := hgf
  obtain ⟨k', hk'⟩ := hgk
  have hg2_pos : 0 < g ^ 2 := by positivity
  let pa : ℕ+ := ⟨a', ha'_pos⟩
  let pb : ℕ+ := ⟨b', hb'_pos⟩
  let pc : ℕ+ := ⟨c', hc'_pos⟩
  refine ⟨pa, pb, pc, ?_, ?_⟩
  · rw [perfectCuboid_iff_nat]
    refine ⟨⟨d', ?_⟩, ⟨e', ?_⟩, ⟨f', ?_⟩, ⟨k', ?_⟩⟩
    · exact Nat.eq_of_mul_eq_mul_left hg2_pos (by
        calc g ^ 2 * (a' ^ 2 + b' ^ 2) = (g * a') ^ 2 + (g * b') ^ 2 := by ring
          _ = d ^ 2 := by rw [← ha', ← hb', hd]
          _ = g ^ 2 * d' ^ 2 := by rw [hd']; ring)
    · exact Nat.eq_of_mul_eq_mul_left hg2_pos (by
        calc g ^ 2 * (a' ^ 2 + c' ^ 2) = (g * a') ^ 2 + (g * c') ^ 2 := by ring
          _ = e ^ 2 := by rw [← ha', ← hc', he]
          _ = g ^ 2 * e' ^ 2 := by rw [he']; ring)
    · exact Nat.eq_of_mul_eq_mul_left hg2_pos (by
        calc g ^ 2 * (b' ^ 2 + c' ^ 2) = (g * b') ^ 2 + (g * c') ^ 2 := by ring
          _ = f ^ 2 := by rw [← hb', ← hc', hf]
          _ = g ^ 2 * f' ^ 2 := by rw [hf']; ring)
    · exact Nat.eq_of_mul_eq_mul_left hg2_pos (by
        calc g ^ 2 * (a' ^ 2 + b' ^ 2 + c' ^ 2) = (g * a') ^ 2 + (g * b') ^ 2 + (g * c') ^ 2 := by ring
          _ = k ^ 2 := by rw [← ha', ← hb', ← hc', hk]
          _ = g ^ 2 * k' ^ 2 := by rw [hk']; ring)
  · unfold IsPrimitiveTriple
    change Nat.gcd a' (Nat.gcd b' c') = 1
    have hmul : g * Nat.gcd a' (Nat.gcd b' c') = g := by
      calc g * Nat.gcd a' (Nat.gcd b' c')
          = Nat.gcd (g * a') (g * Nat.gcd b' c') := (Nat.gcd_mul_left g a' _).symm
        _ = Nat.gcd (g * a') (Nat.gcd (g * b') (g * c')) := by rw [Nat.gcd_mul_left g b' c']
        _ = g := by rw [← ha', ← hb', ← hc']
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hmul)

/-! ## Section 2: Pairwise Distinctness of ALL Euler Brick & Hyper-Brick Edges -/

private lemma even_of_two_dvd_sq {n : ℕ} (h : 2 ∣ n ^ 2) : 2 ∣ n :=
  Nat.prime_two.dvd_of_dvd_pow h

/-- Pure-`ℕ` infinite descent: `2 * x ^ 2 ≠ y ^ 2` for every `x > 0`. -/
theorem no_pos_two_mul_sq_eq_sq : ∀ x y : ℕ, 0 < x → 2 * x ^ 2 ≠ y ^ 2 := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro y hx hxy
    have hy2 : 2 ∣ y := even_of_two_dvd_sq ⟨x ^ 2, by linarith⟩
    obtain ⟨y', rfl⟩ := hy2
    have hx2_eq : x ^ 2 = 2 * y' ^ 2 := by linarith
    have hx2 : 2 ∣ x := even_of_two_dvd_sq ⟨y' ^ 2, hx2_eq⟩
    obtain ⟨x', rfl⟩ := hx2
    have hx'_pos : 0 < x' := by linarith
    have hx'_lt : x' < 2 * x' := by linarith
    exact ih x' hx'_lt y' hx'_pos (by linarith)

/-- **Pairwise Distinctness of Euler Brick Edges:**
No Euler brick can have two equal edges (`a ≠ b ∧ a ≠ c ∧ b ≠ c`). -/
theorem eulerBrick_sides_pairwise_ne {a b c : ℕ+} (h : IsEulerBrick a b c) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  rw [eulerBrick_iff_nat] at h
  obtain ⟨⟨d, hd⟩, ⟨e, he⟩, ⟨f, hf⟩⟩ := h
  refine ⟨fun hab => ?_, fun hac => ?_, fun hbc => ?_⟩
  · subst hab; exact no_pos_two_mul_sq_eq_sq (a : ℕ) d a.pos (by linarith)
  · subst hac; exact no_pos_two_mul_sq_eq_sq (a : ℕ) e a.pos (by linarith)
  · subst hbc; exact no_pos_two_mul_sq_eq_sq (b : ℕ) f b.pos (by linarith)

/-- **All-Dimension Hyper-Brick Injectivity:**
Every `n`-dimensional Euler hyper-brick has strictly pairwise distinct edge lengths. -/
theorem eulerHyperBrick_sides_injective {n : ℕ} {sides : Fin n → ℕ+}
    (h : IsEulerHyperBrick n sides) : Function.Injective sides := by
  intro i j hij
  by_contra hne
  have hsq : IsSquare ((sides i) ^ 2 + (sides j) ^ 2) := h hne
  rw [isSquare_pnat_iff, PNat.add_coe, pnat_sq_val, pnat_sq_val, hij] at hsq
  obtain ⟨d, hd⟩ := hsq
  exact no_pos_two_mul_sq_eq_sq (sides j : ℕ) d (sides j).pos (by linarith)

/-- Every 3-dimensional Euler brick yields a 3-dimensional `IsEulerHyperBrick 3`. -/
theorem eulerBrick_to_hyperBrick3 {a b c : ℕ+} (h : IsEulerBrick a b c) :
    IsEulerHyperBrick 3 ![a, b, c] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [IsEulerBrick, add_comm]

/-! ## Section 3: Sounderson's 1740 Parametric Infinite Family & Minimal Brick `(44, 117, 240)` -/

/-- **Sounderson's 1740 Euler Brick Parametrization:**
Every Pythagorean triple `(u, v, w)` (`u² + v² = w²`) with `u, v, w > 0`, `4v² ≠ w²`, `4u² ≠ w²`
generates an Euler brick `(|u(4v² - w²)|, |v(4u² - w²)|, 4uvw)`. -/
theorem sounderson_euler_brick {u v w : ℤ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hpyth : u ^ 2 + v ^ 2 = w ^ 2) (h1 : 4 * v ^ 2 ≠ w ^ 2) (h2 : 4 * u ^ 2 ≠ w ^ 2) :
    let a0 : ℕ := (u * (4 * v ^ 2 - w ^ 2)).natAbs
    let b0 : ℕ := (v * (4 * u ^ 2 - w ^ 2)).natAbs
    let c0 : ℕ := (4 * u * v * w).natAbs
    ∃ (ha : 0 < a0) (hb : 0 < b0) (hc : 0 < c0),
      IsEulerBrick (mkPNat a0 ha) (mkPNat b0 hb) (mkPNat c0 hc) := by
  intro a0 b0 c0
  have ha_ne : u * (4 * v ^ 2 - w ^ 2) ≠ 0 :=
    mul_ne_zero (ne_of_gt hu) (sub_ne_zero.mpr h1)
  have hb_ne : v * (4 * u ^ 2 - w ^ 2) ≠ 0 :=
    mul_ne_zero (ne_of_gt hv) (sub_ne_zero.mpr h2)
  have hc_ne : 4 * u * v * w ≠ 0 := by positivity
  have ha : 0 < a0 := Int.natAbs_pos.mpr ha_ne
  have hb : 0 < b0 := Int.natAbs_pos.mpr hb_ne
  have hc : 0 < c0 := Int.natAbs_pos.mpr hc_ne
  refine ⟨ha, hb, hc, ?_⟩
  rw [eulerBrick_iff_nat]
  have ha_sq : ((a0 : ℤ) ^ 2) = (u * (4 * v ^ 2 - w ^ 2)) ^ 2 := by
    simp only [a0, Int.natAbs_sq]
  have hb_sq : ((b0 : ℤ) ^ 2) = (v * (4 * u ^ 2 - w ^ 2)) ^ 2 := by
    simp only [b0, Int.natAbs_sq]
  have hc_sq : ((c0 : ℤ) ^ 2) = (4 * u * v * w) ^ 2 := by
    simp only [c0, Int.natAbs_sq]
  refine ⟨⟨(w ^ 3).natAbs, ?_⟩, ⟨(u * (4 * v ^ 2 + w ^ 2)).natAbs, ?_⟩,
    ⟨(v * (4 * u ^ 2 + w ^ 2)).natAbs, ?_⟩⟩
  · have hZ : (a0 : ℤ) ^ 2 + (b0 : ℤ) ^ 2 = ((w ^ 3).natAbs : ℤ) ^ 2 := by
      rw [ha_sq, hb_sq, Int.natAbs_sq]
      have hw2 : w ^ 2 = u ^ 2 + v ^ 2 := hpyth.symm
      have hpoly : (u * (4 * v ^ 2 - (u ^ 2 + v ^ 2))) ^ 2 +
          (v * (4 * u ^ 2 - (u ^ 2 + v ^ 2))) ^ 2 = (u ^ 2 + v ^ 2) ^ 3 := by ring
      rw [hw2, hpoly, ← hw2]; ring
    exact_mod_cast hZ
  · have hZ : (a0 : ℤ) ^ 2 + (c0 : ℤ) ^ 2 = ((u * (4 * v ^ 2 + w ^ 2)).natAbs : ℤ) ^ 2 := by
      rw [ha_sq, hc_sq, Int.natAbs_sq]; ring
    exact_mod_cast hZ
  · have hZ : (b0 : ℤ) ^ 2 + (c0 : ℤ) ^ 2 = ((v * (4 * u ^ 2 + w ^ 2)).natAbs : ℤ) ^ 2 := by
      rw [hb_sq, hc_sq, Int.natAbs_sq]; ring
    exact_mod_cast hZ

/-- **Smallest Euler Brick Certificate `(44, 117, 240)`** (face diagonals `125`, `244`, `267`). -/
theorem eulerBrick_44_117_240 :
    IsEulerBrick (mkPNat 44 (by norm_num)) (mkPNat 117 (by norm_num)) (mkPNat 240 (by norm_num)) := by
  rw [eulerBrick_iff_nat]
  exact ⟨⟨125, by simp [mkPNat_val]⟩, ⟨244, by simp [mkPNat_val]⟩, ⟨267, by simp [mkPNat_val]⟩⟩

/-- `(44, 117, 240)` is NOT a perfect cuboid (`270² = 72900 < 73225 < 73441 = 271²`). -/
theorem not_perfectCuboid_44_117_240 :
    ¬ IsPerfectCuboid (mkPNat 44 (by norm_num)) (mkPNat 117 (by norm_num)) (mkPNat 240 (by norm_num)) := by
  rw [perfectCuboid_iff_nat]
  rintro ⟨_, _, _, ⟨g, hg⟩⟩
  change 44 ^ 2 + 117 ^ 2 + 240 ^ 2 = g ^ 2 at hg
  have hlt : 270 < g := by nlinarith
  have hgt : g < 271 := by nlinarith
  linarith

/-- **Infinitely Many Euler Bricks (Arbitrarily Large Distinct Triples):**
For every `k ≥ 1`, Sounderson's construction on the primitive Pythagorean triple
`(4k² - 1, 4k, 4k² + 1)` yields an Euler brick whose third edge exceeds `k`. -/
theorem infinitely_many_eulerBricks (k : ℕ) (hk : 1 ≤ k) :
    ∃ a b c : ℕ+, IsEulerBrick a b c ∧ k < (c : ℕ) := by
  let u : ℤ := 4 * (k : ℤ) ^ 2 - 1
  let v : ℤ := 4 * (k : ℤ)
  let w : ℤ := 4 * (k : ℤ) ^ 2 + 1
  have hkZ : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have hu : 0 < u := by dsimp only [u]; nlinarith
  have hv : 0 < v := by dsimp only [v]; nlinarith
  have hw : 0 < w := by dsimp only [w]; nlinarith
  have hpyth : u ^ 2 + v ^ 2 = w ^ 2 := by dsimp only [u, v, w]; ring
  have h1 : 4 * v ^ 2 ≠ w ^ 2 := by
    intro heq
    have hdiff : 16 * (k : ℤ) ^ 4 - 56 * (k : ℤ) ^ 2 + 1 = 0 := by
      dsimp only [v, w] at heq; linarith
    have hk2 : (k : ℤ) = 1 ∨ 2 ≤ (k : ℤ) := by
      rcases lt_or_eq_of_le hkZ with hlt | heq1
      · right; linarith
      · left; exact heq1.symm
    rcases hk2 with h1k | h2k
    · rw [h1k] at hdiff; norm_num at hdiff
    · have : 0 < 16 * (k : ℤ) ^ 4 - 56 * (k : ℤ) ^ 2 + 1 := by
        have h4 : 4 ≤ (k : ℤ) ^ 2 := by nlinarith
        nlinarith
      linarith
  have h2 : 4 * u ^ 2 ≠ w ^ 2 := by
    intro heq
    have hdiff : 48 * (k : ℤ) ^ 4 - 40 * (k : ℤ) ^ 2 + 3 = 0 := by
      dsimp only [u, w] at heq; linarith
    have : 0 < 48 * (k : ℤ) ^ 4 - 40 * (k : ℤ) ^ 2 + 3 := by
      have h1sq : 1 ≤ (k : ℤ) ^ 2 := by nlinarith
      nlinarith
    linarith
  obtain ⟨ha, hb, hc, hbrick⟩ := sounderson_euler_brick hu hv hw hpyth h1 h2
  refine ⟨mkPNat _ ha, mkPNat _ hb, mkPNat _ hc, hbrick, ?_⟩
  have hpos : 0 ≤ 4 * u * v * w := by positivity
  have hval : ((4 * u * v * w).natAbs : ℤ) = 4 * u * v * w := Int.natAbs_of_nonneg hpos
  have hltZ : (k : ℤ) < 4 * u * v * w := by dsimp only [u, v, w]; nlinarith
  exact_mod_cast (hval.symm ▸ hltZ)

/-! ## Section 4: `2`-adic (`64 ∣ abc`), `3`-adic (`27 ∣ abc`), Mod-`5` & Mod-`11` Obstructions on Euler Bricks -/

private lemma nat_sq_mod4 (x : ℕ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  have hlt : x % 4 < 4 := Nat.mod_lt x (by norm_num)
  rw [Nat.pow_mod]
  interval_cases (x % 4) <;> norm_num

private lemma nat_sq_mod8_of_odd {x : ℕ} (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  have hlt : x % 8 < 8 := Nat.mod_lt x (by norm_num)
  have hodd : (x % 8) % 2 = 1 := by
    have : (x % 8) % 2 = x % 2 := Nat.mod_mod_of_dvd x (by norm_num : 2 ∣ 8)
    rw [this, hx]
  rw [Nat.pow_mod]
  interval_cases h : (x % 8) <;> first | (norm_num at hodd; done) | norm_num

private lemma not_both_odd_of_pyth {x y z : ℕ} (h : x ^ 2 + y ^ 2 = z ^ 2) :
    ¬ (x % 2 = 1 ∧ y % 2 = 1) := by
  rintro ⟨hx, hy⟩
  have hx4 : x ^ 2 % 4 = 1 := by
    have := Nat.mod_mod_of_dvd (x ^ 2) (by norm_num : 4 ∣ 8)
    rw [nat_sq_mod8_of_odd hx] at this; norm_num at this; exact this.symm
  have hy4 : y ^ 2 % 4 = 1 := by
    have := Nat.mod_mod_of_dvd (y ^ 2) (by norm_num : 4 ∣ 8)
    rw [nat_sq_mod8_of_odd hy] at this; norm_num at this; exact this.symm
  have hz4 : z ^ 2 % 4 = 2 := by
    rw [← h, Nat.add_mod, hx4, hy4]
  rcases nat_sq_mod4 z with h0 | h1 <;> linarith

private lemma four_dvd_even_of_pyth_odd {x y z : ℕ} (h : x ^ 2 + y ^ 2 = z ^ 2)
    (hx : x % 2 = 1) : 4 ∣ y := by
  have hy_even : y % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one y with h0 | h1
    · exact h0
    · exact absurd ⟨hx, h1⟩ (not_both_odd_of_pyth h)
  obtain ⟨y1, rfl⟩ := Nat.dvd_of_mod_eq_zero hy_even
  have hz_odd : z % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one z with h0 | h1
    · exfalso
      have hmod := congrArg (· % 2) h
      rw [Nat.add_mod, Nat.pow_mod x, hx, show (2 * y1) ^ 2 = 2 * (2 * y1 ^ 2) by ring,
        Nat.mul_mod_right, Nat.pow_mod z, h0] at hmod
      norm_num at hmod
    · exact h1
  have hx8 := nat_sq_mod8_of_odd hx
  have hz8 := nat_sq_mod8_of_odd hz_odd
  have hy1_even : y1 % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one y1 with h0 | h1
    · exact h0
    · exfalso
      have h4 : (2 * y1) ^ 2 % 8 = 4 := by
        have hy1_8 := nat_sq_mod8_of_odd h1
        have hq : y1 ^ 2 = 8 * (y1 ^ 2 / 8) + 1 := by
          have := Nat.div_add_mod (y1 ^ 2) 8; linarith
        have heq : (2 * y1) ^ 2 = 8 * (4 * (y1 ^ 2 / 8)) + 4 := by linarith
        rw [heq, Nat.mul_add_mod]
      have hmod := congrArg (· % 8) h
      rw [Nat.add_mod, hx8, h4, hz8] at hmod
      norm_num at hmod
  obtain ⟨y2, rfl⟩ := Nat.dvd_of_mod_eq_zero hy1_even
  exact ⟨y2, by ring⟩

private lemma sixtyfour_dvd_of_pyth_odd_a {a b c d e f : ℕ}
    (hd : a ^ 2 + b ^ 2 = d ^ 2) (he : a ^ 2 + c ^ 2 = e ^ 2) (hf : b ^ 2 + c ^ 2 = f ^ 2)
    (ha : a % 2 = 1) : 64 ∣ b * c := by
  obtain ⟨b2, rfl⟩ := four_dvd_even_of_pyth_odd hd ha
  obtain ⟨c2, rfl⟩ := four_dvd_even_of_pyth_odd he ha
  have hf4 : 4 ∣ f := dvd_of_sq_dvd_sq ⟨b2 ^ 2 + c2 ^ 2, by rw [← hf]; ring⟩
  obtain ⟨f2, rfl⟩ := hf4
  have hpyth2 : b2 ^ 2 + c2 ^ 2 = f2 ^ 2 := by nlinarith
  rcases Nat.mod_two_eq_zero_or_one b2 with hb0 | hb1
  · rcases Nat.mod_two_eq_zero_or_one c2 with hc0 | hc1
    · obtain ⟨b3, rfl⟩ := Nat.dvd_of_mod_eq_zero hb0
      obtain ⟨c3, rfl⟩ := Nat.dvd_of_mod_eq_zero hc0
      exact ⟨b3 * c3, by ring⟩
    · obtain ⟨b3, rfl⟩ := four_dvd_even_of_pyth_odd (by linarith : c2 ^ 2 + b2 ^ 2 = f2 ^ 2) hc1
      exact ⟨b3 * c2, by ring⟩
  · obtain ⟨c3, rfl⟩ := four_dvd_even_of_pyth_odd hpyth2 hb1
    exact ⟨b2 * c3, by ring⟩

/-- **`2`-adic Obstruction (`64 ∣ a * b * c`):**
Every primitive Euler brick has one odd edge and two even edges divisible by `4`, with
`64 ∣ a * b * c`. -/
theorem eulerBrick_primitive_64_dvd {a b c : ℕ+} (h : IsEulerBrick a b c)
    (hprim : IsPrimitiveTriple a b c) : 64 ∣ (a : ℕ) * (b : ℕ) * (c : ℕ) := by
  rw [eulerBrick_iff_nat] at h
  obtain ⟨⟨d, hd⟩, ⟨e, he⟩, ⟨f, hf⟩⟩ := h
  rcases Nat.mod_two_eq_zero_or_one (a : ℕ) with ha0 | ha1
  · rcases Nat.mod_two_eq_zero_or_one (b : ℕ) with hb0 | hb1
    · rcases Nat.mod_two_eq_zero_or_one (c : ℕ) with hc0 | hc1
      · exfalso
        have h2g : 2 ∣ Nat.gcd (a : ℕ) (Nat.gcd (b : ℕ) (c : ℕ)) :=
          Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha0)
            (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hb0) (Nat.dvd_of_mod_eq_zero hc0))
        rw [hprim] at h2g
        exact absurd (Nat.le_of_dvd (by norm_num) h2g) (by norm_num)
      · have h64 := sixtyfour_dvd_of_pyth_odd_a (by linarith : (c : ℕ) ^ 2 + (a : ℕ) ^ 2 = e ^ 2)
          (by linarith : (c : ℕ) ^ 2 + (b : ℕ) ^ 2 = f ^ 2) hd hc1
        exact dvd_mul_of_dvd_left h64 (c : ℕ)
    · have h64 := sixtyfour_dvd_of_pyth_odd_a (by linarith : (b : ℕ) ^ 2 + (a : ℕ) ^ 2 = d ^ 2)
        hf he hb1
      obtain ⟨k, hk⟩ := h64
      exact ⟨k * (b : ℕ), by nlinarith⟩
  · have h64 := sixtyfour_dvd_of_pyth_odd_a hd he hf ha1
    obtain ⟨k, hk⟩ := h64
    exact ⟨k * (a : ℕ), by nlinarith⟩

private lemma three_dvd_of_pyth {x y z : ℕ} (h : x ^ 2 + y ^ 2 = z ^ 2) :
    3 ∣ x ∨ 3 ∣ y := by
  by_contra hnot
  push Not at hnot
  have hsq3 : ∀ n : ℕ, ¬ 3 ∣ n → n ^ 2 % 3 = 1 := by
    intro n hn
    have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
    have hne : n % 3 ≠ 0 := fun h0 => hn (Nat.dvd_of_mod_eq_zero h0)
    rw [Nat.pow_mod]
    interval_cases h3 : (n % 3) <;> simp_all
  have hx := hsq3 x hnot.1
  have hy := hsq3 y hnot.2
  have hz : z ^ 2 % 3 = 2 := by rw [← h, Nat.add_mod, hx, hy]
  have hlt : z % 3 < 3 := Nat.mod_lt z (by norm_num)
  rw [Nat.pow_mod] at hz
  interval_cases (z % 3) <;> norm_num at hz

private lemma twentyseven_dvd_of_two_mul3 {x y z : ℕ} (hx : 3 ∣ x) (hy : 3 ∣ y)
    (h : x ^ 2 + y ^ 2 = z ^ 2) : 27 ∣ x * y := by
  obtain ⟨x1, rfl⟩ := hx
  obtain ⟨y1, rfl⟩ := hy
  have hz3 : 3 ∣ z := dvd_of_sq_dvd_sq ⟨x1 ^ 2 + y1 ^ 2, by rw [← h]; ring⟩
  obtain ⟨z1, rfl⟩ := hz3
  rcases three_dvd_of_pyth (by nlinarith : x1 ^ 2 + y1 ^ 2 = z1 ^ 2) with ⟨x2, rfl⟩ | ⟨y2, rfl⟩
  · exact ⟨x2 * y1, by ring⟩
  · exact ⟨x1 * y2, by ring⟩

/-- **`3`-adic Obstruction (`27 ∣ a * b * c`):**
Every Euler brick (primitive or not!) has at least two edges divisible by `3`, and one of
those two divisible by `9`, forcing `27 ∣ a * b * c`. -/
theorem eulerBrick_27_dvd {a b c : ℕ+} (h : IsEulerBrick a b c) :
    27 ∣ (a : ℕ) * (b : ℕ) * (c : ℕ) := by
  rw [eulerBrick_iff_nat] at h
  obtain ⟨⟨d, hd⟩, ⟨e, he⟩, ⟨f, hf⟩⟩ := h
  rcases three_dvd_of_pyth hd with ha3 | hb3
  · rcases three_dvd_of_pyth hf with hb3 | hc3
    · exact dvd_mul_of_dvd_left (twentyseven_dvd_of_two_mul3 ha3 hb3 hd) (c : ℕ)
    · obtain ⟨k, hk⟩ := twentyseven_dvd_of_two_mul3 ha3 hc3 he
      exact ⟨k * (b : ℕ), by nlinarith⟩
  · rcases three_dvd_of_pyth he with ha3 | hc3
    · exact dvd_mul_of_dvd_left (twentyseven_dvd_of_two_mul3 ha3 hb3 hd) (c : ℕ)
    · obtain ⟨k, hk⟩ := twentyseven_dvd_of_two_mul3 hb3 hc3 hf
      exact ⟨k * (a : ℕ), by nlinarith⟩

private lemma zmod_scale_brick {p : ℕ} [Fact p.Prime] {a b c d e f : ℕ}
    (hd : a ^ 2 + b ^ 2 = d ^ 2) (he : a ^ 2 + c ^ 2 = e ^ 2) (hf : b ^ 2 + c ^ 2 = f ^ 2)
    (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) (hc : ¬ p ∣ c) :
    ∃ x y t1 t2 t3 : ℕ, 0 < x ∧ x < p ∧ 0 < y ∧ y < p ∧
      (x ^ 2 + 1) % p = t1 ^ 2 % p ∧
      (y ^ 2 + 1) % p = t2 ^ 2 % p ∧
      (x ^ 2 + y ^ 2) % p = t3 ^ 2 % p := by
  have ha0 : (a : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hb0 : (b : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hc0 : (c : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  let u : ZMod p := (a : ZMod p) * (c : ZMod p)⁻¹
  let v : ZMod p := (b : ZMod p) * (c : ZMod p)⁻¹
  have hu0 : u ≠ 0 := mul_ne_zero ha0 (inv_ne_zero hc0)
  have hv0 : v ≠ 0 := mul_ne_zero hb0 (inv_ne_zero hc0)
  have hde : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = (d : ZMod p) ^ 2 := by
    have h := congrArg (Nat.cast (R := ZMod p)) hd; push_cast at h; exact h
  have hee : (a : ZMod p) ^ 2 + (c : ZMod p) ^ 2 = (e : ZMod p) ^ 2 := by
    have h := congrArg (Nat.cast (R := ZMod p)) he; push_cast at h; exact h
  have hfe : (b : ZMod p) ^ 2 + (c : ZMod p) ^ 2 = (f : ZMod p) ^ 2 := by
    have h := congrArg (Nat.cast (R := ZMod p)) hf; push_cast at h; exact h
  let w1 : ZMod p := (e : ZMod p) * (c : ZMod p)⁻¹
  let w2 : ZMod p := (f : ZMod p) * (c : ZMod p)⁻¹
  let w3 : ZMod p := (d : ZMod p) * (c : ZMod p)⁻¹
  have hw1 : u ^ 2 + 1 = w1 ^ 2 := by dsimp only [u, w1]; field_simp [hc0]; exact hee
  have hw2 : v ^ 2 + 1 = w2 ^ 2 := by dsimp only [v, w2]; field_simp [hc0]; exact hfe
  have hw3 : u ^ 2 + v ^ 2 = w3 ^ 2 := by dsimp only [u, v, w3]; field_simp [hc0]; exact hde
  refine ⟨u.val, v.val, w1.val, w2.val, w3.val,
    Nat.pos_of_ne_zero (fun h0 => hu0 ((ZMod.val_eq_zero u).mp h0)), u.val_lt,
    Nat.pos_of_ne_zero (fun h0 => hv0 ((ZMod.val_eq_zero v).mp h0)), v.val_lt, ?_, ?_, ?_⟩
  · exact (ZMod.natCast_eq_natCast_iff' _ _ p).mp (by push_cast; simp only [ZMod.natCast_zmod_val]; exact hw1)
  · exact (ZMod.natCast_eq_natCast_iff' _ _ p).mp (by push_cast; simp only [ZMod.natCast_zmod_val]; exact hw2)
  · exact (ZMod.natCast_eq_natCast_iff' _ _ p).mp (by push_cast; simp only [ZMod.natCast_zmod_val]; exact hw3)

private lemma mod5_sq_mem (t : ℕ) : t ^ 2 % 5 ∈ ({0, 1, 4} : Finset ℕ) := by
  rw [Nat.pow_mod]
  have hlt : t % 5 < 5 := Nat.mod_lt t (by norm_num)
  interval_cases (t % 5) <;> norm_num

private lemma mod5_sq_succ {x : ℕ} (hx0 : 0 < x) (hx : x < 5)
    (h : (x ^ 2 + 1) % 5 ∈ ({0, 1, 4} : Finset ℕ)) : x ^ 2 % 5 = 4 := by
  interval_cases x <;> first | (norm_num at h; done) | norm_num

/-- **Mod-`5` Obstruction (`5 ∣ a * b * c`):** Every Euler brick has an edge divisible by `5`. -/
theorem eulerBrick_five_dvd {a b c : ℕ+} (h : IsEulerBrick a b c) :
    5 ∣ (a : ℕ) * (b : ℕ) * (c : ℕ) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  by_contra hnot
  have ha : ¬ 5 ∣ (a : ℕ) := fun h1 => hnot (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _)
  have hb : ¬ 5 ∣ (b : ℕ) := fun h1 => hnot (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _)
  have hc : ¬ 5 ∣ (c : ℕ) := fun h1 => hnot (dvd_mul_of_dvd_right h1 _)
  rw [eulerBrick_iff_nat] at h
  obtain ⟨⟨d, hd⟩, ⟨e, he⟩, ⟨f, hf⟩⟩ := h
  obtain ⟨x, y, t1, t2, t3, hx0, hx5, hy0, hy5, ht1, ht2, ht3⟩ :=
    zmod_scale_brick (p := 5) hd he hf ha hb hc
  have hx4 := mod5_sq_succ hx0 hx5 (ht1 ▸ mod5_sq_mem t1)
  have hy4 := mod5_sq_succ hy0 hy5 (ht2 ▸ mod5_sq_mem t2)
  have hmem := mod5_sq_mem t3
  rw [← ht3, Nat.add_mod, hx4, hy4] at hmem
  norm_num at hmem

private lemma mod11_sq_mem (t : ℕ) : t ^ 2 % 11 ∈ ({0, 1, 3, 4, 5, 9} : Finset ℕ) := by
  rw [Nat.pow_mod]
  have hlt : t % 11 < 11 := Nat.mod_lt t (by norm_num)
  interval_cases (t % 11) <;> norm_num

private lemma mod11_sq_succ {x : ℕ} (hx0 : 0 < x) (hx : x < 11)
    (h : (x ^ 2 + 1) % 11 ∈ ({0, 1, 3, 4, 5, 9} : Finset ℕ)) :
    x ^ 2 % 11 = 3 ∨ x ^ 2 % 11 = 4 := by
  interval_cases x <;> first | (norm_num at h; done) | norm_num

/-- **Mod-`11` Obstruction (`11 ∣ a * b * c`):** Every Euler brick has an edge divisible by `11`. -/
theorem eulerBrick_eleven_dvd {a b c : ℕ+} (h : IsEulerBrick a b c) :
    11 ∣ (a : ℕ) * (b : ℕ) * (c : ℕ) := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  by_contra hnot
  have ha : ¬ 11 ∣ (a : ℕ) := fun h1 => hnot (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _)
  have hb : ¬ 11 ∣ (b : ℕ) := fun h1 => hnot (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _)
  have hc : ¬ 11 ∣ (c : ℕ) := fun h1 => hnot (dvd_mul_of_dvd_right h1 _)
  rw [eulerBrick_iff_nat] at h
  obtain ⟨⟨d, hd⟩, ⟨e, he⟩, ⟨f, hf⟩⟩ := h
  obtain ⟨x, y, t1, t2, t3, hx0, hx11, hy0, hy11, ht1, ht2, ht3⟩ :=
    zmod_scale_brick (p := 11) hd he hf ha hb hc
  have hx := mod11_sq_succ hx0 hx11 (ht1 ▸ mod11_sq_mem t1)
  have hy := mod11_sq_succ hy0 hy11 (ht2 ▸ mod11_sq_mem t2)
  have hmem := mod11_sq_mem t3
  rw [← ht3, Nat.add_mod] at hmem
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] at hmem <;> norm_num at hmem

/-- **Combined Primitive Euler Brick Obstruction (`95,040 ∣ a * b * c`):**
Every primitive Euler brick satisfies `95040 = 2 ^ 6 * 3 ^ 3 * 5 * 11 ∣ a * b * c`. -/
theorem eulerBrick_primitive_95040_dvd {a b c : ℕ+} (h : IsEulerBrick a b c)
    (hprim : IsPrimitiveTriple a b c) : 95040 ∣ (a : ℕ) * (b : ℕ) * (c : ℕ) := by
  have h64 := eulerBrick_primitive_64_dvd h hprim
  have h27 := eulerBrick_27_dvd h
  have h5 := eulerBrick_five_dvd h
  have h11 := eulerBrick_eleven_dvd h
  have h1 : 64 * 27 ∣ (a : ℕ) * (b : ℕ) * (c : ℕ) :=
    (by norm_num : Nat.Coprime 64 27).mul_dvd_of_dvd_of_dvd h64 h27
  have h2 : 64 * 27 * 5 ∣ (a : ℕ) * (b : ℕ) * (c : ℕ) :=
    (by norm_num : Nat.Coprime (64 * 27) 5).mul_dvd_of_dvd_of_dvd h1 h5
  have h3 : 64 * 27 * 5 * 11 ∣ (a : ℕ) * (b : ℕ) * (c : ℕ) :=
    (by norm_num : Nat.Coprime (64 * 27 * 5) 11).mul_dvd_of_dvd_of_dvd h2 h11
  simpa only [show 64 * 27 * 5 * 11 = 95040 by norm_num] using h3

/-! ## Section 5: Space-Diagonal Obstructions (`7`, `19`) & Master `12,640,320` Perfect Cuboid Theorem -/

private lemma zmod_scale_cuboid {p : ℕ} [Fact p.Prime] {a b c d e f g : ℕ}
    (hd : a ^ 2 + b ^ 2 = d ^ 2) (he : a ^ 2 + c ^ 2 = e ^ 2)
    (hf : b ^ 2 + c ^ 2 = f ^ 2) (hg : a ^ 2 + b ^ 2 + c ^ 2 = g ^ 2)
    (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) (hc : ¬ p ∣ c) :
    ∃ x y t1 t2 t3 t4 : ℕ, 0 < x ∧ x < p ∧ 0 < y ∧ y < p ∧
      (x ^ 2 + 1) % p = t1 ^ 2 % p ∧
      (y ^ 2 + 1) % p = t2 ^ 2 % p ∧
      (x ^ 2 + y ^ 2) % p = t3 ^ 2 % p ∧
      (x ^ 2 + y ^ 2 + 1) % p = t4 ^ 2 % p := by
  have ha0 : (a : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hb0 : (b : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hc0 : (c : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  let u : ZMod p := (a : ZMod p) * (c : ZMod p)⁻¹
  let v : ZMod p := (b : ZMod p) * (c : ZMod p)⁻¹
  have hu0 : u ≠ 0 := mul_ne_zero ha0 (inv_ne_zero hc0)
  have hv0 : v ≠ 0 := mul_ne_zero hb0 (inv_ne_zero hc0)
  have hde : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = (d : ZMod p) ^ 2 := by
    have h := congrArg (Nat.cast (R := ZMod p)) hd; push_cast at h; exact h
  have hee : (a : ZMod p) ^ 2 + (c : ZMod p) ^ 2 = (e : ZMod p) ^ 2 := by
    have h := congrArg (Nat.cast (R := ZMod p)) he; push_cast at h; exact h
  have hfe : (b : ZMod p) ^ 2 + (c : ZMod p) ^ 2 = (f : ZMod p) ^ 2 := by
    have h := congrArg (Nat.cast (R := ZMod p)) hf; push_cast at h; exact h
  have hge : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 + (c : ZMod p) ^ 2 = (g : ZMod p) ^ 2 := by
    have h := congrArg (Nat.cast (R := ZMod p)) hg; push_cast at h; exact h
  let w1 : ZMod p := (e : ZMod p) * (c : ZMod p)⁻¹
  let w2 : ZMod p := (f : ZMod p) * (c : ZMod p)⁻¹
  let w3 : ZMod p := (d : ZMod p) * (c : ZMod p)⁻¹
  let w4 : ZMod p := (g : ZMod p) * (c : ZMod p)⁻¹
  have hw1 : u ^ 2 + 1 = w1 ^ 2 := by dsimp only [u, w1]; field_simp [hc0]; exact hee
  have hw2 : v ^ 2 + 1 = w2 ^ 2 := by dsimp only [v, w2]; field_simp [hc0]; exact hfe
  have hw3 : u ^ 2 + v ^ 2 = w3 ^ 2 := by dsimp only [u, v, w3]; field_simp [hc0]; exact hde
  have hw4 : u ^ 2 + v ^ 2 + 1 = w4 ^ 2 := by dsimp only [u, v, w4]; field_simp [hc0]; exact hge
  refine ⟨u.val, v.val, w1.val, w2.val, w3.val, w4.val,
    Nat.pos_of_ne_zero (fun h0 => hu0 ((ZMod.val_eq_zero u).mp h0)), u.val_lt,
    Nat.pos_of_ne_zero (fun h0 => hv0 ((ZMod.val_eq_zero v).mp h0)), v.val_lt, ?_, ?_, ?_, ?_⟩
  · exact (ZMod.natCast_eq_natCast_iff' _ _ p).mp (by push_cast; simp only [ZMod.natCast_zmod_val]; exact hw1)
  · exact (ZMod.natCast_eq_natCast_iff' _ _ p).mp (by push_cast; simp only [ZMod.natCast_zmod_val]; exact hw2)
  · exact (ZMod.natCast_eq_natCast_iff' _ _ p).mp (by push_cast; simp only [ZMod.natCast_zmod_val]; exact hw3)
  · exact (ZMod.natCast_eq_natCast_iff' _ _ p).mp (by push_cast; simp only [ZMod.natCast_zmod_val]; exact hw4)

private lemma mod7_sq_mem (t : ℕ) : t ^ 2 % 7 ∈ ({0, 1, 2, 4} : Finset ℕ) := by
  rw [Nat.pow_mod]
  have hlt : t % 7 < 7 := Nat.mod_lt t (by norm_num)
  interval_cases (t % 7) <;> norm_num

private lemma mod7_sq_succ {x : ℕ} (hx0 : 0 < x) (hx : x < 7)
    (h : (x ^ 2 + 1) % 7 ∈ ({0, 1, 2, 4} : Finset ℕ)) : x ^ 2 % 7 = 1 := by
  interval_cases x <;> first | (norm_num at h; done) | norm_num

/-- **Mod-`7` Space-Diagonal Obstruction (`7 ∣ a * b * c`):**
Every perfect cuboid has an edge divisible by `7` (whereas Euler brick `(44, 117, 240)` does not). -/
theorem perfectCuboid_seven_dvd {a b c : ℕ+} (h : IsPerfectCuboid a b c) :
    7 ∣ (a : ℕ) * (b : ℕ) * (c : ℕ) := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  by_contra hnot
  have ha : ¬ 7 ∣ (a : ℕ) := fun h1 => hnot (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _)
  have hb : ¬ 7 ∣ (b : ℕ) := fun h1 => hnot (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _)
  have hc : ¬ 7 ∣ (c : ℕ) := fun h1 => hnot (dvd_mul_of_dvd_right h1 _)
  rw [perfectCuboid_iff_nat] at h
  obtain ⟨⟨d, hd⟩, ⟨e, he⟩, ⟨f, hf⟩, ⟨g, hg⟩⟩ := h
  obtain ⟨x, y, t1, t2, _, t4, hx0, hx7, hy0, hy7, ht1, ht2, _, ht4⟩ :=
    zmod_scale_cuboid (p := 7) hd he hf hg ha hb hc
  have hx1 := mod7_sq_succ hx0 hx7 (ht1 ▸ mod7_sq_mem t1)
  have hy1 := mod7_sq_succ hy0 hy7 (ht2 ▸ mod7_sq_mem t2)
  have hmem := mod7_sq_mem t4
  rw [← ht4, Nat.add_mod (x ^ 2 + y ^ 2), Nat.add_mod (x ^ 2), hx1, hy1] at hmem
  norm_num at hmem

private lemma mod19_sq_mem (t : ℕ) :
    t ^ 2 % 19 ∈ ({0, 1, 4, 5, 6, 7, 9, 11, 16, 17} : Finset ℕ) := by
  rw [Nat.pow_mod]
  have hlt : t % 19 < 19 := Nat.mod_lt t (by norm_num)
  interval_cases (t % 19) <;> norm_num

private lemma mod19_sq_succ {x : ℕ} (hx0 : 0 < x) (hx : x < 19)
    (h : (x ^ 2 + 1) % 19 ∈ ({0, 1, 4, 5, 6, 7, 9, 11, 16, 17} : Finset ℕ)) :
    x ^ 2 % 19 = 4 ∨ x ^ 2 % 19 = 5 ∨ x ^ 2 % 19 = 6 ∨ x ^ 2 % 19 = 16 := by
  interval_cases x <;> first | (norm_num at h; done) | norm_num

/-- **Mod-`19` Space-Diagonal Obstruction (`19 ∣ a * b * c`):**
Every perfect cuboid has an edge divisible by `19` (whereas Euler brick `(44, 117, 240)` does not). -/
theorem perfectCuboid_nineteen_dvd {a b c : ℕ+} (h : IsPerfectCuboid a b c) :
    19 ∣ (a : ℕ) * (b : ℕ) * (c : ℕ) := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  by_contra hnot
  have ha : ¬ 19 ∣ (a : ℕ) := fun h1 => hnot (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _)
  have hb : ¬ 19 ∣ (b : ℕ) := fun h1 => hnot (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _)
  have hc : ¬ 19 ∣ (c : ℕ) := fun h1 => hnot (dvd_mul_of_dvd_right h1 _)
  rw [perfectCuboid_iff_nat] at h
  obtain ⟨⟨d, hd⟩, ⟨e, he⟩, ⟨f, hf⟩, ⟨g, hg⟩⟩ := h
  obtain ⟨x, y, t1, t2, t3, t4, hx0, hx19, hy0, hy19, ht1, ht2, ht3, ht4⟩ :=
    zmod_scale_cuboid (p := 19) hd he hf hg ha hb hc
  have hx := mod19_sq_succ hx0 hx19 (ht1 ▸ mod19_sq_mem t1)
  have hy := mod19_sq_succ hy0 hy19 (ht2 ▸ mod19_sq_mem t2)
  have hmem3 := mod19_sq_mem t3
  have hmem4 := mod19_sq_mem t4
  rw [← ht3, Nat.add_mod] at hmem3
  rw [← ht4, Nat.add_mod (x ^ 2 + y ^ 2), Nat.add_mod (x ^ 2)] at hmem4
  rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
    (rw [hx, hy] at hmem3 hmem4; first | (norm_num at hmem3; done) | norm_num at hmem4)

/-- **Master Primitive Perfect Cuboid Divisibility Theorem (`12,640,320 ∣ a * b * c`):**
Every primitive perfect cuboid `(a, b, c)` satisfies
`12640320 = 2 ^ 6 * 3 ^ 3 * 5 * 7 * 11 * 19 ∣ a * b * c`. -/
theorem perfectCuboid_primitive_12640320_dvd {a b c : ℕ+} (h : IsPerfectCuboid a b c)
    (hprim : IsPrimitiveTriple a b c) : 12640320 ∣ (a : ℕ) * (b : ℕ) * (c : ℕ) := by
  have h95040 := eulerBrick_primitive_95040_dvd h.1 hprim
  have h7 := perfectCuboid_seven_dvd h
  have h19 := perfectCuboid_nineteen_dvd h
  have h1 : 95040 * 7 ∣ (a : ℕ) * (b : ℕ) * (c : ℕ) :=
    (by norm_num : Nat.Coprime 95040 7).mul_dvd_of_dvd_of_dvd h95040 h7
  have h2 : 95040 * 7 * 19 ∣ (a : ℕ) * (b : ℕ) * (c : ℕ) :=
    (by norm_num : Nat.Coprime (95040 * 7) 19).mul_dvd_of_dvd_of_dvd h1 h19
  simpa only [show 95040 * 7 * 19 = 12640320 by norm_num] using h2

end ExactFlickerTheorem.Research.PegBoard119
