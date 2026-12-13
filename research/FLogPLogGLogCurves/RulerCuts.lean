module

public import Goldbach.Research.PairedContinuation.ZeroDiscoveryGoldbach4WOverlapAndFLogPLogIntegerSandwichBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FLogPLogGLogCurves

@[expose] public section

open ExactFlickerTheorem.Goldbach.Research.PairedContinuation
open GCircuitDiodeAndRationalWeierstrassBridge
open ZeroDiscoveryGoldbach4WOverlapAndFLogPLogIntegerSandwichBridge
open ExactFlickerTheorem.Topologies.EuclideanFractionSignatures
open ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge

/-- The eligible indices at X are the initial interval ending at the native cut. -/
theorem anchor_initial_segment (A : AnchorSeq) (bound : ∀ i, i ≤ A.prod i)
    {X : ℕ} (hx : 0 < X) (j : ℕ) : A.prod j ≤ X ↔ j ≤ anchorLog A X := by
  have mono : Monotone A.prod := monotone_nat_of_le_succ fun k => by
    rw [AnchorSeq.prod]
    exact Nat.le_mul_of_pos_right _ (A.hpos _)
  unfold anchorLog
  rw [ite_eq_right hx.ne']
  let S := (Finset.range (X+2)).filter (fun k => A.prod k ≤ X)
  have ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by linarith), hx⟩⟩
  rw [dite_eq_left ne]
  constructor
  · intro h
    exact Finset.le_max' S j (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by linarith [bound j]), h⟩)
  · intro h
    exact (mono h).trans (Finset.mem_filter.mp (Finset.max'_mem S ne)).2

/-- Positive addresses have a greatest eligible index. The first active index
skips any duplicate initial marks, in particular 0! = 1!. -/
structure Ruler where
  mark : ℕ → ℕ
  cut : ℕ → ℕ
  first : ℕ
  zero : cut 0 = 0
  pos : ∀ k, 0 < mark k
  start : ∀ {X}, 0 < X → first ≤ cut X
  lower : ∀ {X}, 0 < X → ∀ k, mark k ≤ X ↔ k ≤ cut X
  grow : ∀ {k}, first ≤ k → 2 * mark k ≤ mark (k+1)

theorem cut_bracket (A : Ruler) {X : ℕ} (hx : 0 < X) :
    A.mark (A.cut X) ≤ X ∧ X < A.mark (A.cut X + 1) := by
  exact ⟨(A.lower hx _).mpr le_rfl, lt_of_not_ge fun h =>
    Nat.not_succ_le_self _ ((A.lower hx _).mp h)⟩

theorem cut_unique (A : Ruler) {X k : ℕ} (hx : 0 < X) :
    A.cut X = k ↔ A.mark k ≤ X ∧ X < A.mark (k+1) := by
  constructor
  · rintro rfl
    exact cut_bracket A hx
  · rintro ⟨hl, hu⟩
    exact le_antisymm (Nat.le_of_not_gt fun h => hu.not_ge
      ((A.lower hx _).mpr h)) ((A.lower hx _).mp hl)

theorem cut_mono (A : Ruler) : Monotone A.cut := by
  intro x y h
  obtain rfl | hx := Nat.eq_zero_or_pos x
  · rw [A.zero]
    exact Nat.zero_le _
  exact (A.lower (hx.trans_le h) _).mp ((cut_bracket A hx).1.trans h)

theorem cut_mark (A : Ruler) {k : ℕ} (hk : A.first ≤ k) : A.cut (A.mark k) = k :=
  (cut_unique A (A.pos k)).mpr ⟨le_rfl, by linarith [A.grow hk, A.pos k]⟩

theorem pexp_mark (k : ℕ) : primorialAnchor.prod k = pexp k :=
  (sc_ef07_anchor_prod_eq_stage_and_lighthouses k).1

theorem pexp_step (k : ℕ) : pexp (k+1) = pexp k * nativePrimeAt k := by
  rw [← pexp_mark, ← pexp_mark, AnchorSeq.prod]
  change primorialAnchor.prod k * nativePrimeAt k ^ 1 = _
  rw [pow_one]

def factorialRuler : Ruler where
  mark := flexp
  cut := flog
  first := 1
  zero := by simp [flog, anchorLog]
  pos := factorialAnchor.prod_pos
  start := fun hx => le_trans (Nat.le_add_left 1 _) (plog_lt_flog hx)
  lower := fun hx => anchor_initial_segment factorialAnchor
    (fun i => by rw [factorialAnchor_prod]; exact Nat.self_le_factorial _) hx
  grow := by
    intro k hk
    rw [flexp_eq_factorial, flexp_eq_factorial, Nat.factorial_succ]
    exact Nat.mul_le_mul_right _ (by linarith)

def primorialRuler : Ruler where
  mark := pexp
  cut := plog
  first := 0
  zero := by simp [plog, anchorLog]
  pos := fun k => (pexp_mark k) ▸ primorialAnchor.prod_pos k
  start := fun _ => Nat.zero_le _
  lower := by
    intro x hx k
    rw [← pexp_mark]
    exact anchor_initial_segment primorialAnchor (fun i => by
      rw [pexp_mark]
      exact (Nat.le_succ i).trans ((Nat.self_le_factorial _).trans
        (primorial_ge_succ_factorial i))) hx k
  grow := by
    intro k _
    rw [pexp_step, mul_comm 2]
    exact Nat.mul_le_mul_left _ (nativePrimeAt_prime k).two_le

def squareRuler (A : Ruler) : Ruler where
  mark := fun k => A.mark k ^ 2
  cut := fun x => A.cut (Nat.sqrt x)
  first := A.first
  zero := by simpa using A.zero
  pos := fun k => pow_pos (A.pos k) _
  start := fun hx => A.start (Nat.sqrt_pos.mpr hx)
  lower := fun hx k => Nat.le_sqrt'.symm.trans (A.lower (Nat.sqrt_pos.mpr hx) k)
  grow := by
    intro k hk
    have h := Nat.pow_le_pow_left (A.grow hk) 2
    nlinarith

def sqFlog (X : ℕ) := flog (Nat.sqrt X)
def sqPlog (X : ℕ) := plog (Nat.sqrt X)

theorem flog_galois {X : ℕ} (hx : 0 < X) (k : ℕ) : flexp k ≤ X ↔ k ≤ flog X :=
  factorialRuler.lower hx k

theorem plog_galois {X : ℕ} (hx : 0 < X) (k : ℕ) : pexp k ≤ X ↔ k ≤ plog X :=
  primorialRuler.lower hx k

theorem sqFlog_galois {X : ℕ} (hx : 0 < X) (k : ℕ) : flexp k ^ 2 ≤ X ↔ k ≤ sqFlog X :=
  (squareRuler factorialRuler).lower hx k

theorem sqPlog_galois {X : ℕ} (hx : 0 < X) (k : ℕ) : pexp k ^ 2 ≤ X ↔ k ≤ sqPlog X :=
  (squareRuler primorialRuler).lower hx k

theorem flog_bracket {X : ℕ} (hx : 0 < X) :
    flexp (flog X) ≤ X ∧ X < flexp (flog X + 1) := cut_bracket factorialRuler hx

theorem plog_bracket {X : ℕ} (hx : 0 < X) :
    pexp (plog X) ≤ X ∧ X < pexp (plog X + 1) := cut_bracket primorialRuler hx

theorem sqFlog_bracket {X : ℕ} (hx : 0 < X) :
    flexp (sqFlog X) ^ 2 ≤ X ∧ X < flexp (sqFlog X + 1) ^ 2 :=
  cut_bracket (squareRuler factorialRuler) hx

theorem sqPlog_bracket {X : ℕ} (hx : 0 < X) :
    pexp (sqPlog X) ^ 2 ≤ X ∧ X < pexp (sqPlog X + 1) ^ 2 :=
  cut_bracket (squareRuler primorialRuler) hx

theorem flog_mono : Monotone flog := cut_mono factorialRuler
theorem plog_mono : Monotone plog := cut_mono primorialRuler
theorem sqFlog_mono : Monotone sqFlog := cut_mono (squareRuler factorialRuler)
theorem sqPlog_mono : Monotone sqPlog := cut_mono (squareRuler primorialRuler)

theorem sqFlog_square (N : ℕ) : sqFlog (N ^ 2) = flog N := by rw [sqFlog, Nat.sqrt_eq']
theorem sqPlog_square (N : ℕ) : sqPlog (N ^ 2) = plog N := by rw [sqPlog, Nat.sqrt_eq']

end

end ExactFlickerTheorem.Research.FLogPLogGLogCurves
