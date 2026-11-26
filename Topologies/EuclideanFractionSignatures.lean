module

public import Topologies.Domains.NaturalNumbers
public import Topologies.ModularSignatures
public import Topologies.SignedModularSignatures
public import Mathlib.Data.Rat.Defs

set_option autoImplicit false

namespace ExactFlickerTheorem.Topologies.EuclideanFractionSignatures

@[expose] public section

/-!
# Module `#150` — `Topologies.EuclideanFractionSignatures`
Stage 1 pure discrete (`ℕ / ℤ / ℚ`, `quarantinedRC = false`) extension of
`Topologies.ModularSignatures` (`#011`) and `Topologies.SignedModularSignatures` (`#130`).
Unifies: (1) scale-preserving Euclidean `(Q, r)` fraction signatures (`LAW-2`) and `2 × 2`
unimodular convergent matrices (`det = (-1)^(k+1)`); (2) arbitrary positive anchor mixed-radix
signatures (`AnchorSeq`); (3) the Euclidean ↔ Mixed-Radix Bridge and Kempner / reciprocal
ceilings; (4) pure-discrete `RationalPincer` brackets (`LAW-4`); and (5) dual-mode well-founded
vs. structural fuel-bounded Euclidean execution (`ef26`–`ef28`).
-/

-- === 1. Core Data Structures ===

/-- Exact unreduced rational carrier with strictly positive denominator. -/
structure FractionPair where
  u : ℤ
  v : ℕ
  hv : 0 < v
  deriving DecidableEq, Repr
/-- Signed head Euclidean `(Q, r)` division record obeying `LAW-2`. -/
structure EuclideanQRStep where
  quot : ℤ
  rem : ℕ
  deriving DecidableEq, Repr
/-- Pure `ℕ` tail Euclidean `(Q, r)` division record (`1 ≤ quot` on valid tails). -/
structure NatQRStep where
  quot : ℕ
  rem : ℕ
  deriving DecidableEq, Repr
/-- `2 × 2` unimodular convergent matrix `M_k = [[cNum, cNumPrev], [cDen, cDenPrev]]`. -/
structure ConvergentMatrix where
  cNum : ℤ
  cNumPrev : ℤ
  cDen : ℕ
  cDenPrev : ℕ
  deriving DecidableEq, Repr
/-- Complete scale-preserving Euclidean fraction signature for `u / v`. -/
structure EuclideanFractionSignature where
  input : FractionPair
  headStep : EuclideanQRStep
  tailSteps : List NatQRStep
  scaleGcd : ℕ
  convergents : List ConvergentMatrix
  deriving DecidableEq, Repr
/-- Arbitrary positive multiplicative anchor sequence `F_1, F_2, ...` (`1 ≤ factor m`). -/
structure AnchorSeq where
  factor : ℕ → ℕ
  hpos : ∀ m : ℕ, 1 ≤ factor m
/-- Cumulative anchor product `P_0 = 1`, `P_{m+1} = P_m * F(m + 1)`. -/
def AnchorSeq.prod (A : AnchorSeq) : ℕ → ℕ
  | 0 => 1
  | m + 1 => A.prod m * A.factor (m + 1)
theorem AnchorSeq.prod_pos (A : AnchorSeq) : ∀ m : ℕ, 0 < A.prod m
  | 0 => Nat.zero_lt_one
  | m + 1 => Nat.mul_pos (A.prod_pos m) (Nat.lt_of_lt_of_le Nat.zero_lt_one (A.hpos (m + 1)))
/-- Built-in factorial anchor (`factor 0 = 1`, `factor (m+1) = m + 1`, `prod m = m!`). -/
def factorialAnchor : AnchorSeq where
  factor | 0 => 1 | m + 1 => m + 1
  hpos | 0 => Nat.le_refl 1 | m + 1 => Nat.succ_le_succ (Nat.zero_le m)
theorem factorialAnchor_prod (m : ℕ) : factorialAnchor.prod m = Nat.factorial m := by
  induction m with
  | zero => rfl
  | succ k ih => rw [AnchorSeq.prod, ih, Nat.factorial_succ, Nat.mul_comm]; rfl
/-- Built-in constant radix anchor (`factor _ = B`, `prod m = B ^ m`). -/
def radixAnchor (B : ℕ) (hB : 1 ≤ B) : AnchorSeq where
  factor _ := B
  hpos _ := hB
theorem radixAnchor_prod (B : ℕ) (hB : 1 ≤ B) (m : ℕ) :
    (radixAnchor B hB).prod m = B ^ m := by
  induction m with
  | zero => rfl
  | succ k ih => rw [AnchorSeq.prod, ih, Nat.pow_succ]; rfl
/-- Single mixed-radix place record at depth `m` obeying `LAW-2`. -/
structure MixedRadixPlace where
  place : ℕ
  anchorVal : ℕ
  digit : ℕ
  rem : ℕ
  partialNum : ℤ
  scaleProd : ℕ
  deriving DecidableEq, Repr
/-- Prefix mixed-radix signature for `u / v` along `A` up to depth `K`. -/
structure MixedRadixFractionSignature where
  input : FractionPair
  headQuot : ℤ
  headRem : ℕ
  places : List MixedRadixPlace
  termDepth : Option ℕ
  deriving DecidableEq, Repr
/-- Exact closed rational interval `[loNum / loDen, hiNum / hiDen]` in pure `ℤ/ℕ` arithmetic (`LAW-4`). -/
structure RationalPincer where
  loNum : ℤ
  loDen : ℕ
  hiNum : ℤ
  hiDen : ℕ
  hlo : 0 < loDen
  hhi : 0 < hiDen
  hord : loNum * (hiDen : ℤ) ≤ hiNum * (loDen : ℤ)
  deriving DecidableEq, Repr

-- === 2. Pure Constructive Evaluators (`*Exec`, `*Z`, `*Q`) ===

/-- Exact signed Euclidean `(Q, r)` step wired directly to `#130` `SignedModularSignatures`. -/
def signedQRPairExec (u : ℤ) (v : ℕ) : EuclideanQRStep :=
  let sig := SignedModularSignatures.signedQRSignatureOf u v
  { quot := sig.quotient, rem := sig.remainder }
/-- Pure `ℕ` Euclidean tail returning `(tailSteps, gcd a b)` via well-founded descent on `b`. -/
def euclideanNatTailExec (a b : ℕ) (hb : 0 < b) : List NatQRStep × ℕ :=
  let q := a / b; let r := a % b
  if hr : r = 0 then ([{ quot := q, rem := 0 }], b)
  else
    have _hlt : r < b := Nat.mod_lt a hb
    let (rest, g) := euclideanNatTailExec b r (Nat.pos_of_ne_zero hr)
    ({ quot := q, rem := r } :: rest, g)
termination_by b
/-- Single convergent matrix update `M ↦ M * [[q, 1], [1, 0]]` for `q : ℕ`. -/
def stepConvergentMatrix (M : ConvergentMatrix) (q : ℕ) : ConvergentMatrix :=
  { cNum := (q : ℤ) * M.cNum + M.cNumPrev, cNumPrev := M.cNum
    cDen := q * M.cDen + M.cDenPrev, cDenPrev := M.cDen }
/-- Initial convergent matrix `M_0 = [[q_0, 1], [1, 0]]` (always has `cDen = 1`). -/
def initConvergentMatrix (q0 : ℤ) : ConvergentMatrix :=
  { cNum := q0, cNumPrev := 1, cDen := 1, cDenPrev := 0 }
/-- Builds full convergent matrix list `[M_0, M_1, ..., M_K]` from `q_0` and `tailSteps`. -/
def buildConvergentsAux (M : ConvergentMatrix) : List NatQRStep → List ConvergentMatrix
  | [] => [M]
  | s :: ts => M :: buildConvergentsAux (stepConvergentMatrix M s.quot) ts
def buildConvergentsExec (q0 : ℤ) (tail : List NatQRStep) : List ConvergentMatrix :=
  buildConvergentsAux (initConvergentMatrix q0) tail
/-- Computes the complete scale-preserving Euclidean fraction signature for `x : FractionPair`. -/
def euclideanFractionSigExec (x : FractionPair) : EuclideanFractionSignature :=
  let h := signedQRPairExec x.u x.v
  if hr : h.rem = 0 then
    { input := x, headStep := h, tailSteps := [], scaleGcd := x.v,
      convergents := buildConvergentsExec h.quot [] }
  else
    let (tail, g) := euclideanNatTailExec x.v h.rem (Nat.pos_of_ne_zero hr)
    { input := x, headStep := h, tailSteps := tail, scaleGcd := g,
      convergents := buildConvergentsExec h.quot tail }
/-- Backward exact reconstruction of `(a, b)` from a `Nat` Euclidean tail and `g`. -/
def reconstructNatTailExec : List NatQRStep → ℕ → Option (ℕ × ℕ)
  | [], _ => none
  | [s], g => if s.rem = 0 then some (s.quot * g, g) else none
  | s :: t :: ts, g =>
      match reconstructNatTailExec (t :: ts) g with
      | none => none
      | some (a, b) => if b = s.rem then some (s.quot * a + b, a) else none
/-- Backward lossless reconstruction of unreduced `(u, v)` from `(headStep, tailSteps, g)`. -/
def reconstructUnreducedPairExec (head : EuclideanQRStep) (tail : List NatQRStep) (g : ℕ) :
    Option (ℤ × ℕ) :=
  match tail with
  | [] => if head.rem = 0 then some (head.quot * (g : ℤ), g) else none
  | t :: ts =>
      match reconstructNatTailExec (t :: ts) g with
      | none => none
      | some (vRec, r0Rec) =>
          if r0Rec = head.rem then some (head.quot * (vRec : ℤ) + (r0Rec : ℤ), vRec) else none
/-- Recursive evaluator for the `m`-th mixed-radix place along arbitrary anchor `A`. -/
def mixedRadixPlaceExec (A : AnchorSeq) (x : FractionPair) : ℕ → MixedRadixPlace
  | 0 =>
      let h := signedQRPairExec x.u x.v
      { place := 0, anchorVal := 1, digit := 0, rem := h.rem, partialNum := h.quot, scaleProd := 1 }
  | m + 1 =>
      let prev := mixedRadixPlaceExec A x m; let F := A.factor (m + 1)
      let d := (F * prev.rem) / x.v; let r := (F * prev.rem) % x.v
      { place := m + 1, anchorVal := F, digit := d, rem := r,
        partialNum := (F : ℤ) * prev.partialNum + (d : ℤ), scaleProd := prev.scaleProd * F }
/-- First index `m ≤ depth` where `rem = 0`, if any. -/
def findFirstZeroRemExec (A : AnchorSeq) (x : FractionPair) : ℕ → Option ℕ
  | 0 => if (mixedRadixPlaceExec A x 0).rem = 0 then some 0 else none
  | m + 1 =>
      match findFirstZeroRemExec A x m with
      | some k => some k
      | none => if (mixedRadixPlaceExec A x (m + 1)).rem = 0 then some (m + 1) else none
/-- Builds mixed-radix prefix `[place 1, ..., place depth]` with `termDepth`. -/
def mixedRadixPrefixExec (A : AnchorSeq) (x : FractionPair) (depth : ℕ) :
    MixedRadixFractionSignature :=
  let h := signedQRPairExec x.u x.v
  { input := x, headQuot := h.quot, headRem := h.rem,
    places := (List.range depth).map (fun i => mixedRadixPlaceExec A x (i + 1)),
    termDepth := findFirstZeroRemExec A x depth }
/-- Bounded constructive search for least `m ≤ bound` with `v ∣ m!`. -/
def kempnerSearchAux (v : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | fuel + 1, acc => if v ∣ Nat.factorial acc then acc else kempnerSearchAux v fuel (acc + 1)
/-- Exact Kempner factorial depth `K(v) = min { m | v ∣ m! }` (`0` if `v = 1`). -/
def kempnerDepthExec (v : ℕ) : ℕ := kempnerSearchAux v v 0
/-- Exact `2 × 2` determinant `cNum * cDenPrev - cNumPrev * cDen`. -/
def unimodularDetZ (M : ConvergentMatrix) : ℤ := M.cNum * (M.cDenPrev : ℤ) - M.cNumPrev * (M.cDen : ℤ)
/-- Exact rational readout of a convergent matrix `cNum / cDen`. -/
def convergentQ (M : ConvergentMatrix) : ℚ := Rat.divInt M.cNum (M.cDen : ℤ)
/-- Exact rational readout of a mixed-radix partial sum `partialNum / scaleProd`. -/
def partialValueQ (P : MixedRadixPlace) : ℚ := Rat.divInt P.partialNum (P.scaleProd : ℤ)
/-- Exact rational width `(hiNum * loDen - loNum * hiDen) / (loDen * hiDen)` of a pincer. -/
def pincerWidthQ (I : RationalPincer) : ℚ :=
  Rat.divInt (I.hiNum * (I.loDen : ℤ) - I.loNum * (I.hiDen : ℤ)) (((I.loDen * I.hiDen : ℕ) : ℤ))
/-- Terminal convergent matrix extractor (returns `initConvergentMatrix` on empty fallback). -/
def terminalConvergent (sig : EuclideanFractionSignature) : ConvergentMatrix :=
  sig.convergents.getLastD (initConvergentMatrix sig.headStep.quot)

-- === 3. Auxiliary Native Arithmetic Helpers (Pure Structural Algebra) ===

private theorem divInt_eq_iff_cross {a b c d : ℤ} (hb : b ≠ 0) (hd : d ≠ 0) :
    Rat.divInt a b = Rat.divInt c d ↔ a * d = c * b := by
  rw [Rat.divInt_eq_div, Rat.divInt_eq_div, div_eq_div_iff (Int.cast_ne_zero.mpr hb) (Int.cast_ne_zero.mpr hd)]
  exact_mod_cast Iff.rfl
private theorem getLastD_eq_getElem_last {α : Type} (l : List α) (d : α) (hl : 0 < l.length) :
    l.getLastD d = l[l.length - 1]'(Nat.sub_lt hl Nat.zero_lt_one) := by
  cases l with
  | nil => exact False.elim (Nat.lt_irrefl 0 hl)
  | cons x xs => exact List.getLast_eq_getElem (List.cons_ne_nil x xs)
private theorem int_ediv_unique {z q1 q2 : ℤ} {v r1 r2 : ℕ}
    (h1 : z = q1 * (v : ℤ) + (r1 : ℤ)) (hr1 : r1 < v)
    (h2 : z = q2 * (v : ℤ) + (r2 : ℤ)) (hr2 : r2 < v) : q1 = q2 ∧ r1 = r2 := by
  have hsub : (q1 - q2) * (v : ℤ) = (r2 : ℤ) - (r1 : ℤ) := by linarith
  have hlt1 : (r1 : ℤ) < (v : ℤ) := Int.ofNat_lt.mpr hr1
  have hlt2 : (r2 : ℤ) < (v : ℤ) := Int.ofNat_lt.mpr hr2
  have hq : q1 = q2 := by
    rcases Int.lt_trichotomy q1 q2 with hlt | heq | hgt
    · have hmul := Int.mul_le_mul_of_nonneg_right (Int.le_sub_one_of_lt (Int.sub_neg_of_lt hlt)) (Int.natCast_nonneg v)
      linarith [Int.natCast_nonneg r2]
    · exact heq
    · have hmul := Int.mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt (Int.sub_pos_of_lt hgt)) (Int.natCast_nonneg v)
      linarith [Int.natCast_nonneg r1]
  have hrZ : (r1 : ℤ) = (r2 : ℤ) := by rw [hq, Int.sub_self, Int.zero_mul] at hsub; linarith
  exact ⟨hq, Int.ofNat.inj hrZ⟩
private theorem nat_gcd_eq_of_int_div {u q : ℤ} {v r : ℕ}
    (h : u = q * (v : ℤ) + (r : ℤ)) : Nat.gcd u.natAbs v = Nat.gcd v r := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
    have hdU : (Nat.gcd u.natAbs v : ℤ) ∣ u := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hdV : (Nat.gcd u.natAbs v : ℤ) ∣ (v : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    exact Int.natCast_dvd_natCast.mp ((show (r : ℤ) = u - q * (v : ℤ) by linarith) ▸
      Int.dvd_sub hdU (dvd_mul_of_dvd_right hdV q))
  · apply Nat.dvd_gcd _ (Nat.gcd_dvd_left _ _)
    have hdV : (Nat.gcd v r : ℤ) ∣ (v : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
    have hdR : (Nat.gcd v r : ℤ) ∣ (r : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    exact Int.natCast_dvd.mp (h.symm ▸ Int.dvd_add (dvd_mul_of_dvd_right hdV q) hdR)
private theorem euclideanNatTail_snd_eq_gcd (a b : ℕ) (hb : 0 < b) :
    (euclideanNatTailExec a b hb).2 = Nat.gcd a b := by
  unfold euclideanNatTailExec; by_cases hr : a % b = 0
  · simp only [hr, ↓reduceDIte]; rw [Nat.gcd_comm a b, Nat.gcd_rec, hr, Nat.gcd_zero_left]
  · simp only [hr, ↓reduceDIte]
    have hpos : 0 < a % b := Nat.pos_of_ne_zero hr; have _hlt : a % b < b := Nat.mod_lt a hb
    calc (euclideanNatTailExec b (a % b) hpos).2
        = Nat.gcd b (a % b) := euclideanNatTail_snd_eq_gcd b (a % b) hpos
      _ = Nat.gcd (a % b) b := Nat.gcd_comm _ _
      _ = Nat.gcd b a := (Nat.gcd_rec b a).symm
      _ = Nat.gcd a b := Nat.gcd_comm _ _
termination_by b
private theorem euclideanNatTail_nonempty_and_zero_last (a b : ℕ) (hb : 0 < b) :
    ∃ (init : List NatQRStep) (qLast : ℕ),
      (euclideanNatTailExec a b hb).1 = init ++ [{ quot := qLast, rem := 0 }] := by
  unfold euclideanNatTailExec; by_cases hr : a % b = 0
  · simp only [hr, ↓reduceDIte]; exact ⟨[], a / b, rfl⟩
  · simp only [hr, ↓reduceDIte]; have _hlt : a % b < b := Nat.mod_lt a hb
    rcases euclideanNatTail_nonempty_and_zero_last b (a % b) (Nat.pos_of_ne_zero hr) with ⟨init, qL, hEq⟩
    exact ⟨{ quot := a / b, rem := a % b } :: init, qL, by simp only [hEq, List.cons_append]⟩
termination_by b
private theorem euclideanNatTail_quot_pos (a b : ℕ) (hb : 0 < b) (hba : b ≤ a) :
    ∀ s ∈ (euclideanNatTailExec a b hb).1, 1 ≤ s.quot := by
  unfold euclideanNatTailExec; have hq : 1 ≤ a / b := Nat.div_pos hba hb
  by_cases hr : a % b = 0
  · simp only [hr, ↓reduceDIte, List.mem_singleton]; intro s hs; rw [hs]; exact hq
  · simp only [hr, ↓reduceDIte, List.mem_cons]; have _hlt : a % b < b := Nat.mod_lt a hb
    have ih := euclideanNatTail_quot_pos b (a % b) (Nat.pos_of_ne_zero hr) (Nat.le_of_lt _hlt)
    intro s hs; rcases hs with rfl | hmem; exact hq; exact ih s hmem
termination_by b
private theorem reconstructNatTail_roundtrip (a b : ℕ) (hb : 0 < b) :
    reconstructNatTailExec (euclideanNatTailExec a b hb).1 (euclideanNatTailExec a b hb).2 =
      some (a, b) := by
  unfold euclideanNatTailExec; by_cases hr : a % b = 0
  · simp only [hr, ↓reduceDIte, reconstructNatTailExec, ↓reduceIte]
    have hdiv : a / b * b = a := by have h := Nat.div_add_mod a b; rw [hr, Nat.add_zero, Nat.mul_comm] at h; exact h
    rw [hdiv]
  · simp only [hr, ↓reduceDIte]
    have hpos : 0 < a % b := Nat.pos_of_ne_zero hr; have _hlt : a % b < b := Nat.mod_lt a hb
    have ih := reconstructNatTail_roundtrip b (a % b) hpos
    rcases euclideanNatTail_nonempty_and_zero_last b (a % b) hpos with ⟨init, qLast, hne⟩
    cases htail : (euclideanNatTailExec b (a % b) hpos).1 with
    | nil => rw [htail] at hne; simp at hne
    | cons t ts =>
        rw [htail] at ih; simp only [reconstructNatTailExec, ih, ↓reduceIte]
        have hdm : a / b * b + a % b = a := by rw [Nat.mul_comm]; exact Nat.div_add_mod a b
        rw [hdm]
termination_by b

-- === 4. Group A: Core `LAW-2` Euclidean `(Q, r)` Chain & Scale Recovery (`ef01`–`ef05`) ===

/-- `ef01`: Every signed Euclidean `(Q, r)` step satisfies exact division and remainder bounds. -/
theorem ef01_signedQRPair_spec (x : FractionPair) :
    let s := signedQRPairExec x.u x.v
    x.u = s.quot * (x.v : ℤ) + (s.rem : ℤ) ∧ s.rem < x.v := by
  dsimp only [signedQRPairExec]
  have hrec := SignedModularSignatures.reconstruct_signedQRSignatureOf x.u x.v x.hv
  unfold SignedModularSignatures.reconstructSignedCoord at hrec
  exact ⟨hrec.symm, SignedModularSignatures.signedQRSignatureOf_rem_lt x.u x.v x.hv⟩
/-- `ef02`: The terminal Euclidean divisor equals `Int.gcd x.u x.v`. -/
theorem ef02_euclidean_scaleGcd_eq_gcd (x : FractionPair) :
    (euclideanFractionSigExec x).scaleGcd = Int.gcd x.u x.v := by
  have ⟨hdiv, _⟩ := ef01_signedQRPair_spec x
  unfold euclideanFractionSigExec; dsimp only; simp only [Int.gcd, Int.natAbs_natCast]
  by_cases hr : (signedQRPairExec x.u x.v).rem = 0
  · simp only [hr, ↓reduceDIte]
    have hgcd := nat_gcd_eq_of_int_div hdiv; rw [hr, Nat.gcd_zero_right] at hgcd; exact hgcd.symm
  · simp only [hr, ↓reduceDIte]
    rw [euclideanNatTail_snd_eq_gcd x.v _ (Nat.pos_of_ne_zero hr)]; exact (nat_gcd_eq_of_int_div hdiv).symm
/-- `ef03`: Either `headStep.rem = 0` with empty tail, or `tailSteps` is non-empty and ends in `rem = 0`. -/
theorem ef03_euclidean_steps_nonempty_and_zero_tail (x : FractionPair) :
    let sig := euclideanFractionSigExec x
    (sig.tailSteps = [] ∧ sig.headStep.rem = 0) ∨
    (∃ (init : List NatQRStep) (qLast : ℕ), sig.tailSteps = init ++ [{ quot := qLast, rem := 0 }]) := by
  unfold euclideanFractionSigExec; dsimp only
  by_cases hr : (signedQRPairExec x.u x.v).rem = 0
  · left; simp only [hr, ↓reduceDIte, and_self]
  · right; simp only [hr, ↓reduceDIte]; exact euclideanNatTail_nonempty_and_zero_last x.v _ (Nat.pos_of_ne_zero hr)
/-- `ef04`: Every step strictly after the signed head step has quotient `≥ 1`. -/
theorem ef04_euclidean_tail_quot_pos (x : FractionPair) :
    ∀ s ∈ (euclideanFractionSigExec x).tailSteps, 1 ≤ s.quot := by
  have ⟨_, hlt⟩ := ef01_signedQRPair_spec x
  unfold euclideanFractionSigExec; dsimp only
  by_cases hr : (signedQRPairExec x.u x.v).rem = 0
  · simp only [hr, ↓reduceDIte, List.not_mem_nil, false_implies, implies_true]
  · simp only [hr, ↓reduceDIte]
    exact euclideanNatTail_quot_pos x.v _ (Nat.pos_of_ne_zero hr) (Nat.le_of_lt hlt)
/-- `ef05`: Lossless unreduced `(u, v)` round-trip reconstruction from `(headStep, tailSteps, scaleGcd)`. -/
theorem ef05_euclidean_unreduced_roundtrip (x : FractionPair) :
    let sig := euclideanFractionSigExec x
    reconstructUnreducedPairExec sig.headStep sig.tailSteps sig.scaleGcd = some (x.u, x.v) := by
  have ⟨hdiv, _⟩ := ef01_signedQRPair_spec x
  unfold euclideanFractionSigExec; dsimp only
  by_cases hr : (signedQRPairExec x.u x.v).rem = 0
  · simp only [hr, ↓reduceDIte, reconstructUnreducedPairExec, ↓reduceIte]
    rw [hr, Int.natCast_zero, Int.add_zero] at hdiv; rw [hdiv.symm]
  · simp only [hr, ↓reduceDIte]
    have hpos : 0 < (signedQRPairExec x.u x.v).rem := Nat.pos_of_ne_zero hr
    have hrt := reconstructNatTail_roundtrip x.v (signedQRPairExec x.u x.v).rem hpos
    rcases euclideanNatTail_nonempty_and_zero_last x.v (signedQRPairExec x.u x.v).rem hpos with ⟨init, qL, hne⟩
    cases htail : (euclideanNatTailExec x.v (signedQRPairExec x.u x.v).rem hpos).1 with
    | nil => rw [htail] at hne; simp at hne
    | cons t ts => rw [htail] at hrt; simp only [reconstructUnreducedPairExec, hrt, ↓reduceIte, hdiv.symm]

-- === 5. Group B: Unimodular Convergents & Mediant Bisection (`ef06`–`ef09`) ===

private theorem stepConvergentMatrix_det (M : ConvergentMatrix) (q : ℕ) :
    unimodularDetZ (stepConvergentMatrix M q) = -(unimodularDetZ M) := by
  unfold unimodularDetZ stepConvergentMatrix; dsimp only; push_cast; ring
private theorem buildConvergentsAux_det (M : ConvergentMatrix) (tail : List NatQRStep)
    (baseIdx : ℕ) (hM : unimodularDetZ M = (-1 : ℤ) ^ (baseIdx + 1)) :
    ∀ (k : ℕ) (hk : k < (buildConvergentsAux M tail).length),
      unimodularDetZ ((buildConvergentsAux M tail)[k]'hk) = (-1 : ℤ) ^ (baseIdx + k + 1) := by
  induction tail generalizing M baseIdx with
  | nil => intro k hk; cases k with
      | zero => simpa [buildConvergentsAux] using hM
      | succ _ => simp [buildConvergentsAux] at hk
  | cons s ts ih => intro k hk; cases k with
      | zero => simpa [buildConvergentsAux] using hM
      | succ k' =>
          have hStep : unimodularDetZ (stepConvergentMatrix M s.quot) = (-1 : ℤ) ^ ((baseIdx + 1) + 1) := by
            rw [stepConvergentMatrix_det, hM, pow_succ]; ring
          have hIdx : baseIdx + 1 + k' + 1 = baseIdx + (k' + 1) + 1 := by
            rw [Nat.add_assoc baseIdx 1 k', Nat.add_comm 1 k']
          simpa [buildConvergentsAux, hIdx] using
            ih (stepConvergentMatrix M s.quot) (baseIdx + 1) hStep k' (Nat.lt_of_succ_lt_succ hk)
/-- `ef06`: Every convergent matrix `M_k` is unimodular with `det(M_k) = (-1)^(k+1)`. -/
theorem ef06_convergent_unimodular_det (x : FractionPair)
    (k : ℕ) (hk : k < (euclideanFractionSigExec x).convergents.length) :
    unimodularDetZ ((euclideanFractionSigExec x).convergents[k]'hk) = (-1 : ℤ) ^ (k + 1) := by
  have hInit : ∀ q0 : ℤ, unimodularDetZ (initConvergentMatrix q0) = (-1 : ℤ) ^ (0 + 1) :=
    fun q0 => by simp [unimodularDetZ, initConvergentMatrix]
  unfold euclideanFractionSigExec at hk ⊢; dsimp only at hk ⊢
  by_cases hr : (signedQRPairExec x.u x.v).rem = 0
  · simp only [hr, ↓reduceDIte, buildConvergentsExec] at hk ⊢
    simpa [Nat.zero_add] using buildConvergentsAux_det _ [] 0 (hInit _) k hk
  · simp only [hr, ↓reduceDIte, buildConvergentsExec] at hk ⊢
    simpa [Nat.zero_add] using buildConvergentsAux_det _ _ 0 (hInit _) k hk
private theorem buildConvergentsAux_last (M : ConvergentMatrix) (tail : List NatQRStep)
    (fallback : ConvergentMatrix) :
    (buildConvergentsAux M tail).getLastD fallback =
      tail.foldl (fun acc s => stepConvergentMatrix acc s.quot) M := by
  induction tail generalizing M with
  | nil => rfl
  | cons s ts ih =>
      simp only [buildConvergentsAux, List.foldl_cons]
      have hne : buildConvergentsAux (stepConvergentMatrix M s.quot) ts ≠ [] := by
        cases ts <;> simp [buildConvergentsAux]
      cases hts : buildConvergentsAux (stepConvergentMatrix M s.quot) ts with
      | nil => exact False.elim (hne hts)
      | cons _ _ => have := ih (stepConvergentMatrix M s.quot); rw [hts] at this; simpa [List.getLastD] using this
private theorem foldl_natTail_scale_invariant (u : ℤ) (v a b : ℕ) (hb : 0 < b) (M : ConvergentMatrix)
    (hu : u = M.cNum * (a : ℤ) + M.cNumPrev * (b : ℤ)) (hv : v = M.cDen * a + M.cDenPrev * b) :
    let res := euclideanNatTailExec a b hb
    let M_K := res.1.foldl (fun acc s => stepConvergentMatrix acc s.quot) M
    (res.2 : ℤ) * M_K.cNum = u ∧ res.2 * M_K.cDen = v := by
  unfold euclideanNatTailExec; by_cases hr : a % b = 0
  · simp only [hr, ↓reduceDIte, List.foldl_cons, List.foldl_nil, stepConvergentMatrix]
    have hdiv : a / b * b = a := by have h := Nat.div_add_mod a b; rw [hr, Nat.add_zero, Nat.mul_comm] at h; exact h
    have hdivZ : ((a / b : ℕ) : ℤ) * (b : ℤ) = (a : ℤ) := by exact_mod_cast hdiv
    exact ⟨by calc (b : ℤ) * (((a / b : ℕ) : ℤ) * M.cNum + M.cNumPrev)
                      = M.cNum * (((a / b : ℕ) : ℤ) * (b : ℤ)) + M.cNumPrev * (b : ℤ) := by ring
                    _ = u := by rw [hdivZ]; exact hu.symm,
           by calc b * (a / b * M.cDen + M.cDenPrev)
                      = M.cDen * (a / b * b) + M.cDenPrev * b := by ring
                    _ = v := by rw [hdiv]; exact hv.symm⟩
  · simp only [hr, ↓reduceDIte, List.foldl_cons]
    have hpos : 0 < a % b := Nat.pos_of_ne_zero hr; have _hlt : a % b < b := Nat.mod_lt a hb
    have hdm : a / b * b + a % b = a := by rw [Nat.mul_comm]; exact Nat.div_add_mod a b
    have hdmZ : ((a / b : ℕ) : ℤ) * (b : ℤ) + ((a % b : ℕ) : ℤ) = (a : ℤ) := by exact_mod_cast hdm
    let M' := stepConvergentMatrix M (a / b)
    have hu' : u = M'.cNum * (b : ℤ) + M'.cNumPrev * ((a % b : ℕ) : ℤ) := by
      dsimp only [M', stepConvergentMatrix]
      calc u = M.cNum * (a : ℤ) + M.cNumPrev * (b : ℤ) := hu
           _ = M.cNum * (((a / b : ℕ) : ℤ) * (b : ℤ) + ((a % b : ℕ) : ℤ)) + M.cNumPrev * (b : ℤ) := by rw [← hdmZ]
           _ = (((a / b : ℕ) : ℤ) * M.cNum + M.cNumPrev) * (b : ℤ) + M.cNum * ((a % b : ℕ) : ℤ) := by ring
    have hv' : v = M'.cDen * b + M'.cDenPrev * (a % b) := by
      dsimp only [M', stepConvergentMatrix]
      calc v = M.cDen * a + M.cDenPrev * b := hv
           _ = M.cDen * (a / b * b + a % b) + M.cDenPrev * b := by rw [hdm]
           _ = (a / b * M.cDen + M.cDenPrev) * b + M.cDen * (a % b) := by ring
    exact foldl_natTail_scale_invariant u v b (a % b) hpos M' hu' hv'
termination_by b
/-- `ef07`: The terminal convergent preserves exact unreduced scale: `g * cNum = u`, `g * cDen = v`. -/
theorem ef07_convergent_terminal_scale_preservation (x : FractionPair) :
    let sig := euclideanFractionSigExec x; let M_K := terminalConvergent sig
    (sig.scaleGcd : ℤ) * M_K.cNum = x.u ∧ sig.scaleGcd * M_K.cDen = x.v := by
  have ⟨hdiv, _⟩ := ef01_signedQRPair_spec x
  unfold terminalConvergent euclideanFractionSigExec; dsimp only
  by_cases hr : (signedQRPairExec x.u x.v).rem = 0
  · simp only [hr, ↓reduceDIte, buildConvergentsExec]; rw [buildConvergentsAux_last]
    simp only [List.foldl_nil, initConvergentMatrix]; rw [hr, Int.natCast_zero, Int.add_zero] at hdiv
    exact ⟨by linarith, Nat.mul_one x.v⟩
  · simp only [hr, ↓reduceDIte, buildConvergentsExec]; rw [buildConvergentsAux_last]
    have hpos : 0 < (signedQRPairExec x.u x.v).rem := Nat.pos_of_ne_zero hr
    exact foldl_natTail_scale_invariant x.u x.v x.v _ hpos _
      (by simp only [initConvergentMatrix, Int.one_mul]; exact hdiv)
      (by simp only [initConvergentMatrix, Nat.one_mul, Nat.zero_mul, Nat.add_zero])
/-- `ef08`: Terminal convergent numerator and denominator are strictly coprime (`Int.gcd = 1`). -/
theorem ef08_convergent_terminal_coprime (x : FractionPair) :
    let M_K := terminalConvergent (euclideanFractionSigExec x)
    Int.gcd M_K.cNum (M_K.cDen : ℤ) = 1 := by
  set sig := euclideanFractionSigExec x
  have hlen : 0 < sig.convergents.length := by
    unfold sig euclideanFractionSigExec; by_cases hr : (signedQRPairExec x.u x.v).rem = 0
    · simp [hr, buildConvergentsExec, buildConvergentsAux]
    · simp only [hr, ↓reduceDIte, buildConvergentsExec]
      cases (euclideanNatTailExec x.v _ (Nat.pos_of_ne_zero hr)).1 <;> simp [buildConvergentsAux]
  set k := sig.convergents.length - 1
  have hk : k < sig.convergents.length := Nat.sub_lt hlen Nat.zero_lt_one
  have hdet := ef06_convergent_unimodular_det x k hk
  have hLastEq : terminalConvergent sig = sig.convergents[k]'hk :=
    getLastD_eq_getElem_last sig.convergents (initConvergentMatrix sig.headStep.quot) hlen
  rw [← hLastEq] at hdet
  set M_K := terminalConvergent sig; set d := Int.gcd M_K.cNum (M_K.cDen : ℤ)
  have hdDet : (d : ℤ) ∣ unimodularDetZ M_K :=
    Int.dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _) (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
  rw [hdet] at hdDet
  have hdAbs : d ∣ ((-1 : ℤ) ^ (k + 1)).natAbs := Int.natCast_dvd.mp hdDet
  rw [Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, Nat.one_pow] at hdAbs
  exact Nat.dvd_one.mp hdAbs
/-- `ef09`: Mediant bisection of any unimodular pair lies strictly between and preserves `det = -1`. -/
theorem ef09_mediant_strict_between (a c : ℤ) (b d : ℕ) (hunim : a * (d : ℤ) - c * (b : ℤ) = -1) :
    a * ((b + d : ℕ) : ℤ) < (a + c) * (b : ℤ) ∧ (a + c) * (d : ℤ) < c * ((b + d : ℕ) : ℤ) ∧
    a * ((b + d : ℕ) : ℤ) - (a + c) * (b : ℤ) = -1 ∧ (a + c) * (d : ℤ) - c * ((b + d : ℕ) : ℤ) = -1 := by
  have h1 : a * ((b + d : ℕ) : ℤ) - (a + c) * (b : ℤ) = -1 := by push_cast; linarith
  have h2 : (a + c) * (d : ℤ) - c * ((b + d : ℕ) : ℤ) = -1 := by push_cast; linarith
  exact ⟨by linarith, by linarith, h1, h2⟩

-- === 6. Group C: Generalized Mixed-Radix Lighthouse Carrier (`ef10`–`ef14`) ===

private theorem mixedRadixPlace_scaleProd (A : AnchorSeq) (x : FractionPair) (m : ℕ) :
    (mixedRadixPlaceExec A x m).scaleProd = A.prod m := by
  induction m with | zero => rfl | succ k ih => simp only [mixedRadixPlaceExec, AnchorSeq.prod, ih]
private theorem mixedRadixPlace_rem_lt (A : AnchorSeq) (x : FractionPair) (m : ℕ) :
    (mixedRadixPlaceExec A x m).rem < x.v := by
  cases m with
  | zero => exact (ef01_signedQRPair_spec x).2
  | succ _ => simp only [mixedRadixPlaceExec]; exact Nat.mod_lt _ x.hv
/-- `ef10`: Digit and remainder bounds at every place `m ≥ 1` for arbitrary `A : AnchorSeq`. -/
theorem ef10_mixedRadix_digit_bound (A : AnchorSeq) (x : FractionPair) (m : ℕ) :
    let P := mixedRadixPlaceExec A x (m + 1)
    P.digit < A.factor (m + 1) ∧ P.rem < x.v := by
  dsimp only [mixedRadixPlaceExec]
  have hmul := Nat.mul_lt_mul_of_pos_left (mixedRadixPlace_rem_lt A x m)
    (Nat.lt_of_lt_of_le Nat.zero_lt_one (A.hpos (m + 1)))
  rw [Nat.mul_comm (A.factor (m + 1)) x.v] at hmul
  exact ⟨Nat.div_lt_of_lt_mul hmul, Nat.mod_lt _ x.hv⟩
/-- `ef12` (`FD-2` generalized): Exact cleared-denominator division identity at every place `m`. -/
theorem ef12_mixedRadix_fd2_exact_identity (A : AnchorSeq) (x : FractionPair) (m : ℕ) :
    let P := mixedRadixPlaceExec A x m
    (A.prod m : ℤ) * x.u = P.partialNum * (x.v : ℤ) + (P.rem : ℤ) := by
  induction m with
  | zero => simp only [AnchorSeq.prod, Int.natCast_one, Int.one_mul, mixedRadixPlaceExec]; exact (ef01_signedQRPair_spec x).1
  | succ k ih =>
      set prev := mixedRadixPlaceExec A x k; set F := A.factor (k + 1)
      have hdm : ((F * prev.rem : ℕ) : ℤ) =
          (((F * prev.rem) / x.v : ℕ) : ℤ) * (x.v : ℤ) + (((F * prev.rem) % x.v : ℕ) : ℤ) := by
        have h := Nat.div_add_mod (F * prev.rem) x.v; rw [Nat.mul_comm x.v] at h; exact_mod_cast h.symm
      dsimp only at ih ⊢; simp only [AnchorSeq.prod, mixedRadixPlaceExec]
      calc ((A.prod k * F : ℕ) : ℤ) * x.u
          = (F : ℤ) * ((A.prod k : ℤ) * x.u) := by push_cast; ring
        _ = (F : ℤ) * (prev.partialNum * (x.v : ℤ) + (prev.rem : ℤ)) := by rw [ih]
        _ = ((F : ℤ) * prev.partialNum) * (x.v : ℤ) + ((F * prev.rem : ℕ) : ℤ) := by push_cast; ring
        _ = ((F : ℤ) * prev.partialNum + (((F * prev.rem) / x.v : ℕ) : ℤ)) * (x.v : ℤ) +
              (((F * prev.rem) % x.v : ℕ) : ℤ) := by rw [hdm]; ring
/-- `ef13` (`FD-3` generalized): `(partialNum, rem)` equals the native signed `(Q, r)` signature of `P_m * u`. -/
theorem ef13_mixedRadix_fd3_eq_signedQR (A : AnchorSeq) (x : FractionPair) (m : ℕ) :
    let P := mixedRadixPlaceExec A x m
    let S := signedQRPairExec ((A.prod m : ℤ) * x.u) x.v
    P.partialNum = S.quot ∧ P.rem = S.rem := by
  have ⟨h2, hr2⟩ := ef01_signedQRPair_spec { u := (A.prod m : ℤ) * x.u, v := x.v, hv := x.hv }
  exact int_ediv_unique (ef12_mixedRadix_fd2_exact_identity A x m) (mixedRadixPlace_rem_lt A x m) h2 hr2
/-- `ef11` (`FD-1` generalized): Exact place remainder equals `((P_m * u) mod v)`. -/
theorem ef11_mixedRadix_fd1_rem_eq_scaled_mod (A : AnchorSeq) (x : FractionPair) (m : ℕ) :
    ((mixedRadixPlaceExec A x m).rem : ℤ) = (((A.prod m : ℤ) * x.u) % (x.v : ℤ)) := by
  have hmod := Int.mul_ediv_add_emod ((A.prod m : ℤ) * x.u) (x.v : ℤ)
  have hvp : (0 : ℤ) < (x.v : ℤ) := Int.natCast_pos.mpr x.hv
  have hnn : 0 ≤ ((A.prod m : ℤ) * x.u) % (x.v : ℤ) := Int.emod_nonneg _ (Int.ne_of_gt hvp)
  set rMod := (((A.prod m : ℤ) * x.u) % (x.v : ℤ)).toNat
  have hrModCast : (rMod : ℤ) = ((A.prod m : ℤ) * x.u) % (x.v : ℤ) := Int.toNat_of_nonneg hnn
  have hrModLt : rMod < x.v := by rw [← Int.ofNat_lt, hrModCast]; exact Int.emod_lt_of_pos _ hvp
  have h2 : (A.prod m : ℤ) * x.u = (((A.prod m : ℤ) * x.u) / (x.v : ℤ)) * (x.v : ℤ) + (rMod : ℤ) := by
    rw [hrModCast]; linarith
  have ⟨_, hrEq⟩ := int_ediv_unique (ef12_mixedRadix_fd2_exact_identity A x m) (mixedRadixPlace_rem_lt A x m) h2 hrModLt
  rw [hrEq, hrModCast]
/-- `ef14`: Zero remainder at depth `m` gives exact rational equality and zero tail thereafter. -/
theorem ef14_mixedRadix_zero_rem_exact_rat (A : AnchorSeq) (x : FractionPair) (m : ℕ)
    (hzero : (mixedRadixPlaceExec A x m).rem = 0) :
    partialValueQ (mixedRadixPlaceExec A x m) = Rat.divInt x.u (x.v : ℤ) ∧
    ∀ j : ℕ, (mixedRadixPlaceExec A x (m + j)).rem = 0 ∧
      (0 < j → (mixedRadixPlaceExec A x (m + j)).digit = 0) := by
  have hId := ef12_mixedRadix_fd2_exact_identity A x m; dsimp only at hId
  rw [hzero, Int.natCast_zero, Int.add_zero] at hId
  refine ⟨by unfold partialValueQ; rw [mixedRadixPlace_scaleProd,
      divInt_eq_iff_cross (Int.ne_of_gt (Int.natCast_pos.mpr (A.prod_pos m)))
        (Int.ne_of_gt (Int.natCast_pos.mpr x.hv))]; linarith, ?_⟩
  intro j; induction j with
  | zero => exact ⟨hzero, fun h => False.elim (Nat.lt_irrefl 0 h)⟩
  | succ k ih =>
      rw [Nat.add_succ]
      simp only [mixedRadixPlaceExec, ih.1, Nat.mul_zero, Nat.zero_mod, Nat.zero_div, true_and, implies_true]

-- === 7. Group D: Exact Euclidean ↔ Mixed-Radix Bridge Theorem (`ef15`–`ef17`) ===

/-- `ef15`: Scale-cleared bridge equation unifying Euclidean `(g, cNum_K, cDen_K)` and Mixed-Radix `(N_m, r_m)`. -/
theorem ef15_bridge_scale_cleared_identity (A : AnchorSeq) (x : FractionPair) (m : ℕ) :
    let sig := euclideanFractionSigExec x; let M_K := terminalConvergent sig
    let P := mixedRadixPlaceExec A x m
    (A.prod m : ℤ) * ((sig.scaleGcd : ℤ) * M_K.cNum) =
      P.partialNum * ((sig.scaleGcd : ℤ) * (M_K.cDen : ℤ)) + (P.rem : ℤ) := by
  dsimp only
  have ⟨hu, hv⟩ := ef07_convergent_terminal_scale_preservation x
  have hId := ef12_mixedRadix_fd2_exact_identity A x m; dsimp only at hu hv hId
  have hvZ : ((euclideanFractionSigExec x).scaleGcd : ℤ) *
      ((terminalConvergent (euclideanFractionSigExec x)).cDen : ℤ) = (x.v : ℤ) := by exact_mod_cast hv
  rw [hvZ, hu]; exact hId
/-- `ef16`: The unreduced Euclidean scale `g = gcd(|u|, v)` divides every mixed-radix remainder `r_m`. -/
theorem ef16_bridge_gcd_divides_rem (A : AnchorSeq) (x : FractionPair) (m : ℕ) :
    (euclideanFractionSigExec x).scaleGcd ∣ (mixedRadixPlaceExec A x m).rem := by
  have hB := ef15_bridge_scale_cleared_identity A x m; dsimp only at hB
  exact Int.natCast_dvd_natCast.mp ⟨(A.prod m : ℤ) * (terminalConvergent (euclideanFractionSigExec x)).cNum -
    (mixedRadixPlaceExec A x m).partialNum * ((terminalConvergent (euclideanFractionSigExec x)).cDen : ℤ),
    by linarith⟩
/-- `ef17`: Dividing out `g` maps `(N_m, r_m / g)` onto the reduced Euclidean convergent `(cNum_K, cDen_K)`. -/
theorem ef17_bridge_reduced_rem_equiv (A : AnchorSeq) (x : FractionPair) (m : ℕ) :
    let sig := euclideanFractionSigExec x; let M_K := terminalConvergent sig
    let P := mixedRadixPlaceExec A x m; let S := signedQRPairExec ((A.prod m : ℤ) * M_K.cNum) M_K.cDen
    P.partialNum = S.quot ∧ P.rem / sig.scaleGcd = S.rem := by
  set sig := euclideanFractionSigExec x; set M_K := terminalConvergent sig; set P := mixedRadixPlaceExec A x m
  have ⟨_, hv⟩ := ef07_convergent_terminal_scale_preservation x
  change sig.scaleGcd * M_K.cDen = x.v at hv
  have hgPos : 0 < sig.scaleGcd := (Nat.eq_zero_or_pos _).resolve_left fun h0 => by
    rw [h0, Nat.zero_mul] at hv; exact Nat.ne_of_gt x.hv hv.symm
  have hcDenPos : 0 < M_K.cDen := (Nat.eq_zero_or_pos _).resolve_left fun h0 => by
    rw [h0, Nat.mul_zero] at hv; exact Nat.ne_of_gt x.hv hv.symm
  have hmulRem : sig.scaleGcd * (P.rem / sig.scaleGcd) = P.rem :=
    Nat.mul_div_cancel' (ef16_bridge_gcd_divides_rem A x m)
  have hmulRemZ : (sig.scaleGcd : ℤ) * ((P.rem / sig.scaleGcd : ℕ) : ℤ) = (P.rem : ℤ) := by exact_mod_cast hmulRem
  have hB := ef15_bridge_scale_cleared_identity A x m; dsimp only at hB
  have hReduced : (A.prod m : ℤ) * M_K.cNum = P.partialNum * (M_K.cDen : ℤ) + ((P.rem / sig.scaleGcd : ℕ) : ℤ) :=
    Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.natCast_pos.mpr hgPos)) (by linarith)
  have hRemLt : P.rem / sig.scaleGcd < M_K.cDen :=
    Nat.lt_of_mul_lt_mul_left (by rw [hmulRem, hv]; exact mixedRadixPlace_rem_lt A x m)
  have ⟨h2, hr2⟩ := ef01_signedQRPair_spec { u := (A.prod m : ℤ) * M_K.cNum, v := M_K.cDen, hv := hcDenPos }
  exact int_ediv_unique hReduced hRemLt h2 hr2

-- === 8. Group E: Lighthouse Termination Laws & Reciprocal Pair Ceiling (`ef18`–`ef22`) ===

/-- `ef18`: Mixed-radix expansion terminates by depth `m` iff the reduced denominator divides `A.prod m`. -/
theorem ef18_anchor_terminates_iff_dvd (A : AnchorSeq) (x : FractionPair) (m : ℕ) :
    (mixedRadixPlaceExec A x m).rem = 0 ↔
      (terminalConvergent (euclideanFractionSigExec x)).cDen ∣ A.prod m := by
  set sig := euclideanFractionSigExec x; set M_K := terminalConvergent sig; set P := mixedRadixPlaceExec A x m
  have ⟨hu, hv⟩ := ef07_convergent_terminal_scale_preservation x
  change sig.scaleGcd * M_K.cDen = x.v at hv
  have hgPos : 0 < sig.scaleGcd := (Nat.eq_zero_or_pos _).resolve_left fun h0 => by
    rw [h0, Nat.zero_mul] at hv; exact Nat.ne_of_gt x.hv hv.symm
  have hCop : Nat.Coprime M_K.cDen M_K.cNum.natAbs := by
    rw [Nat.coprime_comm]; simpa only [Int.gcd, Int.natAbs_natCast] using ef08_convergent_terminal_coprime x
  constructor
  · intro hzero
    have hB := ef15_bridge_scale_cleared_identity A x m; dsimp only at hB
    change (A.prod m : ℤ) * ((sig.scaleGcd : ℤ) * M_K.cNum) =
      P.partialNum * ((sig.scaleGcd : ℤ) * (M_K.cDen : ℤ)) + (P.rem : ℤ) at hB
    rw [hzero, Int.natCast_zero, Int.add_zero] at hB
    have hRed : (A.prod m : ℤ) * M_K.cNum = P.partialNum * (M_K.cDen : ℤ) :=
      Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.natCast_pos.mpr hgPos)) (by linarith)
    have hdvdNat : M_K.cDen ∣ A.prod m * M_K.cNum.natAbs := by
      have h := Int.natCast_dvd.mp (⟨P.partialNum, by linarith⟩ : (M_K.cDen : ℤ) ∣ (A.prod m : ℤ) * M_K.cNum)
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at h
    exact hCop.dvd_of_dvd_mul_right hdvdNat
  · intro ⟨t, ht⟩
    have hId := ef12_mixedRadix_fd2_exact_identity A x m; dsimp only at hId
    have hmul : (A.prod m : ℤ) * x.u = ((t : ℤ) * M_K.cNum) * (x.v : ℤ) + (0 : ℤ) := by
      rw [Int.add_zero, ht, ← hu, ← hv]; push_cast; ring
    exact (int_ediv_unique hId (mixedRadixPlace_rem_lt A x m) hmul x.hv).2
private theorem kempnerSearchAux_spec (v : ℕ) :
    ∀ (fuel acc : ℕ),
      (∀ k < acc, ¬ (v ∣ Nat.factorial k)) → (∃ m ≤ acc + fuel, v ∣ Nat.factorial m) →
      v ∣ Nat.factorial (kempnerSearchAux v fuel acc) ∧
      (∀ k < kempnerSearchAux v fuel acc, ¬ (v ∣ Nat.factorial k)) ∧
      kempnerSearchAux v fuel acc ≤ acc + fuel := by
  intro fuel; induction fuel with
  | zero =>
      intro acc hprev ⟨m, hle, hdvd⟩; simp only [kempnerSearchAux, Nat.add_zero] at hle ⊢
      have hmEq : m = acc := (Nat.lt_or_eq_of_le hle).resolve_left fun hlt => hprev m hlt hdvd
      rw [← hmEq]; exact ⟨hdvd, fun k hk => hprev k (hmEq ▸ hk), hmEq ▸ Nat.le_refl acc⟩
  | succ f ih =>
      intro acc hprev hex; unfold kempnerSearchAux; by_cases hnow : v ∣ Nat.factorial acc
      · rw [ite_eq_left hnow]; exact ⟨hnow, hprev, Nat.le_add_right acc (f + 1)⟩
      · rw [ite_eq_right hnow]
        have hprev' : ∀ k < acc + 1, ¬ (v ∣ Nat.factorial k) := fun k hk =>
          (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk)).elim (hprev k) fun heq => heq ▸ hnow
        have ⟨h1, h2, h3⟩ := ih (acc + 1) hprev' (by
          rcases hex with ⟨m, hle, hdvd⟩; exact ⟨m, by rw [Nat.add_right_comm, Nat.add_assoc]; exact hle, hdvd⟩)
        exact ⟨h1, h2, by rw [Nat.add_right_comm, Nat.add_assoc] at h3; exact h3⟩
/-- `ef19`: Under `factorialAnchor`, every rational terminates at exact minimal Kempner depth `K(cDen) ≤ cDen`. -/
theorem ef19_factorial_always_terminates_at_kempner (x : FractionPair) :
    let cDen := (terminalConvergent (euclideanFractionSigExec x)).cDen
    let K := kempnerDepthExec cDen
    (mixedRadixPlaceExec factorialAnchor x K).rem = 0 ∧
    (∀ k < K, (mixedRadixPlaceExec factorialAnchor x k).rem ≠ 0) ∧ K ≤ cDen := by
  set cDen := (terminalConvergent (euclideanFractionSigExec x)).cDen
  have ⟨_, hv⟩ := ef07_convergent_terminal_scale_preservation x
  change (euclideanFractionSigExec x).scaleGcd * cDen = x.v at hv
  have hcDenPos : 0 < cDen := (Nat.eq_zero_or_pos _).resolve_left fun h0 => by
    rw [h0, Nat.mul_zero] at hv; exact Nat.ne_of_gt x.hv hv.symm
  have ⟨hdvd, hmin, hle⟩ := kempnerSearchAux_spec cDen cDen 0
    (fun k hk => False.elim (Nat.not_lt_zero k hk))
    ⟨cDen, by rw [Nat.zero_add], Nat.dvd_factorial hcDenPos (Nat.le_refl cDen)⟩
  exact ⟨(ef18_anchor_terminates_iff_dvd factorialAnchor x _).mpr (by rw [factorialAnchor_prod]; exact hdvd),
    fun k hk hzero => hmin k hk (by rw [ef18_anchor_terminates_iff_dvd, factorialAnchor_prod] at hzero; exact hzero),
    by simpa [kempnerDepthExec, Nat.zero_add] using hle⟩
/-- `ef20`: Pure `ℕ` prime-power obstruction/termination gate (specializes in Stage 4 to `k`-orial anchors). -/
theorem ef20_anchor_power_obstruction (A : AnchorSeq) (x : FractionPair) (m p e : ℕ)
    (hdvdDen : p ^ e ∣ (terminalConvergent (euclideanFractionSigExec x)).cDen)
    (hndvdAnchor : ¬ (p ^ e ∣ A.prod m)) : (mixedRadixPlaceExec A x m).rem ≠ 0 := fun hzero =>
  hndvdAnchor (Nat.dvd_trans hdvdDen ((ef18_anchor_terminates_iff_dvd A x m).mp hzero))
/-- `ef21`: Reciprocal pair `(a + b) / (a * b)` equals `1 / a + 1 / b`, and its reduced denominator divides `lcm a b`. -/
theorem ef21_reciprocal_pair_readout (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    let x : FractionPair := { u := ((a + b : ℕ) : ℤ), v := a * b, hv := Nat.mul_pos ha hb }
    let cDen := (terminalConvergent (euclideanFractionSigExec x)).cDen
    cDen ∣ Nat.lcm a b ∧
    Rat.divInt x.u (x.v : ℤ) = Rat.divInt 1 (a : ℤ) + Rat.divInt 1 (b : ℤ) := by
  let x : FractionPair := { u := ((a + b : ℕ) : ℤ), v := a * b, hv := Nat.mul_pos ha hb }
  have ⟨_, hv⟩ := ef07_convergent_terminal_scale_preservation x
  set g := (euclideanFractionSigExec x).scaleGcd
  set cDen := (terminalConvergent (euclideanFractionSigExec x)).cDen; set d := Nat.gcd a b
  have hdDvdG : d ∣ g := by
    change d ∣ (euclideanFractionSigExec x).scaleGcd
    rw [ef02_euclidean_scaleGcd_eq_gcd x]; simp only [x, Int.gcd, Int.natAbs_natCast]
    exact Nat.dvd_gcd (Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) b)
  rcases hdDvdG with ⟨t, ht⟩
  refine ⟨⟨t, Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left b ha) (by
    calc d * Nat.lcm a b = a * b := Nat.gcd_mul_lcm a b
      _ = g * cDen := hv.symm
      _ = d * (cDen * t) := by rw [ht]; ring)⟩, ?_⟩
  have haQ : ((a : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Int.ne_of_gt (Int.natCast_pos.mpr ha))
  have hbQ : ((b : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Int.ne_of_gt (Int.natCast_pos.mpr hb))
  rw [Rat.divInt_eq_div, Rat.divInt_eq_div, Rat.divInt_eq_div, div_add_div _ _ haQ hbQ]
  push_cast; ring
/-- `ef22`: Reciprocal pair Kempner depth ceiling `K(cDen((a+b)/(ab))) ≤ max(K(a), K(b))`. -/
theorem ef22_reciprocal_pair_kempner_ceiling (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    let x : FractionPair := { u := ((a + b : ℕ) : ℤ), v := a * b, hv := Nat.mul_pos ha hb }
    let cDen := (terminalConvergent (euclideanFractionSigExec x)).cDen
    kempnerDepthExec cDen ≤ max (kempnerDepthExec a) (kempnerDepthExec b) := by
  let x : FractionPair := { u := ((a + b : ℕ) : ℤ), v := a * b, hv := Nat.mul_pos ha hb }
  set cDen := (terminalConvergent (euclideanFractionSigExec x)).cDen
  set M := max (kempnerDepthExec a) (kempnerDepthExec b)
  have hKa := (kempnerSearchAux_spec a a 0 (fun k hk => False.elim (Nat.not_lt_zero k hk))
    ⟨a, by rw [Nat.zero_add], Nat.dvd_factorial ha (Nat.le_refl a)⟩).1
  have hKb := (kempnerSearchAux_spec b b 0 (fun k hk => False.elim (Nat.not_lt_zero k hk))
    ⟨b, by rw [Nat.zero_add], Nat.dvd_factorial hb (Nat.le_refl b)⟩).1
  have hcM : cDen ∣ Nat.factorial M :=
    Nat.dvd_trans (ef21_reciprocal_pair_readout a b ha hb).1 (Nat.lcm_dvd
      (Nat.dvd_trans hKa (Nat.factorial_dvd_factorial (Nat.le_max_left _ _)))
      (Nat.dvd_trans hKb (Nat.factorial_dvd_factorial (Nat.le_max_right _ _))))
  rcases le_or_gt (kempnerDepthExec cDen) M with hle | hgt
  · exact hle
  · exact False.elim ((ef19_factorial_always_terminates_at_kempner x).2.1 M hgt
      ((ef18_anchor_terminates_iff_dvd factorialAnchor x M).mpr (by rw [factorialAnchor_prod]; exact hcM)))

-- === 9. Group F: Pure Discrete Rational Pincers (`ef23`–`ef25`) ===

/-- `ef23`: Any unimodular convergent matrix with positive denominators induces a width-`1/(s * s')` pincer. -/
def convergentPincerOf (M : ConvergentMatrix) (hDen : 0 < M.cDen) (hPrev : 0 < M.cDenPrev)
    (hDet : unimodularDetZ M = 1 ∨ unimodularDetZ M = -1) : RationalPincer :=
  if h1 : unimodularDetZ M = 1 then
    { loNum := M.cNumPrev, loDen := M.cDenPrev, hiNum := M.cNum, hiDen := M.cDen,
      hlo := hPrev, hhi := hDen, hord := by unfold unimodularDetZ at h1; linarith }
  else
    { loNum := M.cNum, loDen := M.cDen, hiNum := M.cNumPrev, hiDen := M.cDenPrev,
      hlo := hDen, hhi := hPrev,
      hord := by have hneg := hDet.resolve_left h1; unfold unimodularDetZ at hneg; linarith }
theorem ef23_convergent_alternating_pincer_width (M : ConvergentMatrix)
    (hDen : 0 < M.cDen) (hPrev : 0 < M.cDenPrev)
    (hDet : unimodularDetZ M = 1 ∨ unimodularDetZ M = -1) :
    pincerWidthQ (convergentPincerOf M hDen hPrev hDet) =
      Rat.divInt 1 (((M.cDen * M.cDenPrev : ℕ) : ℤ)) := by
  unfold convergentPincerOf pincerWidthQ; by_cases h1 : unimodularDetZ M = 1
  · simp only [h1, ↓reduceDIte]
    have hnum : M.cNum * (M.cDenPrev : ℤ) - M.cNumPrev * (M.cDen : ℤ) = 1 := h1
    rw [hnum, Nat.mul_comm M.cDenPrev M.cDen]
  · simp only [h1, ↓reduceDIte]; have hneg := hDet.resolve_left h1; unfold unimodularDetZ at hneg
    rw [show M.cNumPrev * (M.cDen : ℤ) - M.cNum * (M.cDenPrev : ℤ) = 1 by linarith]
/-- Stream generators for `φ = [1; 1, 1, ...]` and `√2 = [1; 2, 2, ...]`. -/
def phiConvergent : ℕ → ConvergentMatrix
  | 0 => initConvergentMatrix 1 | k + 1 => stepConvergentMatrix (phiConvergent k) 1
def sqrt2Convergent : ℕ → ConvergentMatrix
  | 0 => initConvergentMatrix 1 | k + 1 => stepConvergentMatrix (sqrt2Convergent k) 2
/-- `ef24`: Exact integer quadratic residuals for `φ` and `√2` convergent streams. -/
theorem ef24_quadratic_residual_invariance (k : ℕ) :
    let P := phiConvergent k; let S := sqrt2Convergent k
    (P.cNum * P.cNum - P.cNum * (P.cDen : ℤ) - (P.cDen : ℤ) * (P.cDen : ℤ) = (-1 : ℤ) ^ (k + 1)) ∧
    (S.cNum * S.cNum - 2 * ((S.cDen : ℤ) * (S.cDen : ℤ)) = (-1 : ℤ) ^ (k + 1)) := by
  have hPhiInv : ∀ n : ℕ, (phiConvergent n).cNumPrev = ((phiConvergent n).cDen : ℤ) ∧
      (phiConvergent n).cNum = ((phiConvergent n).cDen : ℤ) + ((phiConvergent n).cDenPrev : ℤ) ∧
      unimodularDetZ (phiConvergent n) = (-1 : ℤ) ^ (n + 1) := by
    intro n; induction n with
    | zero => simp [phiConvergent, initConvergentMatrix, unimodularDetZ]
    | succ j ih => rcases ih with ⟨h1, h2, h3⟩; refine
        ⟨by simp only [phiConvergent, stepConvergentMatrix, Nat.one_mul, Int.natCast_add]; exact h2,
         by simp only [phiConvergent, stepConvergentMatrix, Int.natCast_one, Int.one_mul, Nat.one_mul, Int.natCast_add]; rw [h1, h2],
         by rw [phiConvergent, stepConvergentMatrix_det, h3, pow_succ]; ring⟩
  have hSqrt2Inv : ∀ n : ℕ, (sqrt2Convergent n).cNum + (sqrt2Convergent n).cNumPrev = 2 * ((sqrt2Convergent n).cDen : ℤ) ∧
      ((sqrt2Convergent n).cDen : ℤ) + ((sqrt2Convergent n).cDenPrev : ℤ) = (sqrt2Convergent n).cNum ∧
      (sqrt2Convergent n).cNum * (sqrt2Convergent n).cNum -
        2 * (((sqrt2Convergent n).cDen : ℤ) * ((sqrt2Convergent n).cDen : ℤ)) = (-1 : ℤ) ^ (n + 1) := by
    intro n; induction n with
    | zero => simp [sqrt2Convergent, initConvergentMatrix]
    | succ j ih =>
        rcases ih with ⟨h1, h2, h3⟩
        have hpNext : (sqrt2Convergent (j + 1)).cNum = (sqrt2Convergent j).cNum + 2 * ((sqrt2Convergent j).cDen : ℤ) := by
          simp only [sqrt2Convergent, stepConvergentMatrix]; push_cast; linarith
        have hsNext : ((sqrt2Convergent (j + 1)).cDen : ℤ) = (sqrt2Convergent j).cNum + ((sqrt2Convergent j).cDen : ℤ) := by
          simp only [sqrt2Convergent, stepConvergentMatrix]; push_cast; linarith
        refine ⟨by rw [hpNext, hsNext]; simp only [sqrt2Convergent, stepConvergentMatrix]; linarith,
          by rw [hpNext, hsNext]; simp only [sqrt2Convergent, stepConvergentMatrix]; linarith,
          by rw [hpNext, hsNext, pow_succ]; nlinarith⟩
  exact ⟨by rcases hPhiInv k with ⟨h1, h2, h3⟩; unfold unimodularDetZ at h3; nlinarith, (hSqrt2Inv k).2.2⟩
/-- `ef25`: Factorial-base rational pincers (general unit width `1/m!` and Euler tail width `1/(m·m!)`). -/
def factorialUnitPincer (N : ℤ) (m : ℕ) : RationalPincer :=
  { loNum := N, loDen := Nat.factorial m, hiNum := N + 1, hiDen := Nat.factorial m,
    hlo := Nat.factorial_pos m, hhi := Nat.factorial_pos m,
    hord := by nlinarith [Int.natCast_nonneg (Nat.factorial m)] }
def eulerTailPincer (N : ℤ) (m : ℕ) (hm : 0 < m) : RationalPincer :=
  { loNum := N, loDen := Nat.factorial m, hiNum := (m : ℤ) * N + 1, hiDen := m * Nat.factorial m,
    hlo := Nat.factorial_pos m, hhi := Nat.mul_pos hm (Nat.factorial_pos m),
    hord := by push_cast; nlinarith [Int.natCast_nonneg (Nat.factorial m)] }
theorem ef25_factorial_tail_pincer (N : ℤ) (m : ℕ) (hm : 0 < m) :
    pincerWidthQ (factorialUnitPincer N m) = Rat.divInt 1 ((Nat.factorial m : ℤ)) ∧
    pincerWidthQ (eulerTailPincer N m hm) = Rat.divInt 1 (((m * Nat.factorial m : ℕ) : ℤ)) := by
  have hFne : (Nat.factorial m : ℤ) ≠ 0 := Int.ne_of_gt (Int.natCast_pos.mpr (Nat.factorial_pos m))
  have hmFne : ((m * Nat.factorial m : ℕ) : ℤ) ≠ 0 :=
    Int.ne_of_gt (Int.natCast_pos.mpr (Nat.mul_pos hm (Nat.factorial_pos m)))
  exact ⟨by unfold pincerWidthQ factorialUnitPincer; dsimp only
            rw [divInt_eq_iff_cross (by push_cast; exact Int.mul_ne_zero hFne hFne) hFne]; push_cast; ring,
         by unfold pincerWidthQ eulerTailPincer; dsimp only
            rw [divInt_eq_iff_cross (by push_cast; exact Int.mul_ne_zero hFne (by push_cast at hmFne; exact hmFne)) hmFne]
            push_cast; ring⟩

-- === 10. Dual-Mode Execution & First-Class Carrier Selector (`ef26`–`ef28`) ===

/-- Purely structural (fuel-bounded) evaluator for the `ℕ` Euclidean `(Q, r)` tail. -/
def euclideanNatTailFuelExec : ℕ → ℕ → ℕ → List NatQRStep × ℕ
  | 0, _, b => ([], b)
  | fuel + 1, a, b =>
      let q := a / b; let r := a % b
      if r = 0 then ([{ quot := q, rem := 0 }], b)
      else let (rest, g) := euclideanNatTailFuelExec fuel b r; ({ quot := q, rem := r } :: rest, g)
/-- Structural fuel-bounded variant of `euclideanFractionSigExec` (avoids WF unfolding). -/
def euclideanFractionSigFuelExec (x : FractionPair) : EuclideanFractionSignature :=
  let h := signedQRPairExec x.u x.v
  if h.rem = 0 then
    { input := x, headStep := h, tailSteps := [], scaleGcd := x.v,
      convergents := buildConvergentsExec h.quot [] }
  else
    let (tail, g) := euclideanNatTailFuelExec h.rem x.v h.rem
    { input := x, headStep := h, tailSteps := tail, scaleGcd := g,
      convergents := buildConvergentsExec h.quot tail }
/-- `ef26`: Structural fuel-bounded Euclidean tail equals well-founded `Nat.mod_lt` tail whenever `b ≤ fuel`. -/
theorem ef26_euclideanNatTail_fuel_eq_wf :
    ∀ (fuel a b : ℕ) (hb : 0 < b), b ≤ fuel →
      euclideanNatTailFuelExec fuel a b = euclideanNatTailExec a b hb
  | 0, _, _, hb, hle => False.elim (Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le hb hle))
  | fuel + 1, a, b, hb, hle => by
      unfold euclideanNatTailFuelExec euclideanNatTailExec; by_cases hr : a % b = 0
      · simp only [hr, ↓reduceIte, ↓reduceDIte]
      · simp only [hr, ↓reduceIte, ↓reduceDIte]
        rw [ef26_euclideanNatTail_fuel_eq_wf fuel b (a % b) (Nat.pos_of_ne_zero hr)
          (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.mod_lt a hb) hle))]
/-- `ef26b`: Full signature equivalence between structural fuel and well-founded Euclidean evaluators. -/
theorem ef26b_euclideanFractionSig_fuel_eq_wf (x : FractionPair) :
    euclideanFractionSigFuelExec x = euclideanFractionSigExec x := by
  unfold euclideanFractionSigFuelExec euclideanFractionSigExec; dsimp only
  by_cases hr : (signedQRPairExec x.u x.v).rem = 0
  · simp only [hr, ↓reduceIte, ↓reduceDIte]
  · simp only [hr, ↓reduceIte, ↓reduceDIte]
    rw [ef26_euclideanNatTail_fuel_eq_wf _ x.v _ (Nat.pos_of_ne_zero hr) (Nat.le_refl _)]
/-- First-class selector letting downstream modules choose either Euclidean or Mixed-Radix views. -/
inductive FractionViewMode where
  | euclideanWF
  | euclideanFuel
  | factorial (depth : ℕ)
  | radix (B : ℕ) (hB : 1 ≤ B) (depth : ℕ)
  | customAnchor (A : AnchorSeq) (depth : ℕ)
/-- Tagged output carrier returned by `fractionViewExec`. -/
inductive FractionViewResult where
  | euclidean (sig : EuclideanFractionSignature)
  | mixedRadix (sig : MixedRadixFractionSignature)
  deriving DecidableEq, Repr
/-- Dispatches a `FractionPair` into whichever representation mode the caller selects. -/
def fractionViewExec : FractionViewMode → FractionPair → FractionViewResult
  | .euclideanWF, x => .euclidean (euclideanFractionSigExec x)
  | .euclideanFuel, x => .euclidean (euclideanFractionSigFuelExec x)
  | .factorial depth, x => .mixedRadix (mixedRadixPrefixExec factorialAnchor x depth)
  | .radix B hB depth, x => .mixedRadix (mixedRadixPrefixExec (radixAnchor B hB) x depth)
  | .customAnchor A depth, x => .mixedRadix (mixedRadixPrefixExec A x depth)
/-- Paired dual-carrier bundle exposing Euclidean and Mixed-Radix views side-by-side. -/
structure DualFractionBundle where
  euc : EuclideanFractionSignature
  mix : MixedRadixFractionSignature
  deriving DecidableEq, Repr
def dualFractionBundleExec (A : AnchorSeq) (depth : ℕ) (x : FractionPair) : DualFractionBundle :=
  { euc := euclideanFractionSigExec x, mix := mixedRadixPrefixExec A x depth }
/-- `ef27`: Both Euclidean view modes (`euclideanWF` and `euclideanFuel`) are provably identical. -/
theorem ef27_fractionView_euclidean_modes_eq (x : FractionPair) :
    fractionViewExec .euclideanWF x = fractionViewExec .euclideanFuel x := by
  simp only [fractionViewExec, ef26b_euclideanFractionSig_fuel_eq_wf]
/-- `ef28`: One-line specialization recovering `FD-1`, `FD-2`, `FD-3` directly for `factorialAnchor` (`P_m = m!`). -/
theorem ef28_factorial_fd_specialization (x : FractionPair) (m : ℕ) :
    let P := mixedRadixPlaceExec factorialAnchor x m
    let S := signedQRPairExec ((Nat.factorial m : ℤ) * x.u) x.v
    ((P.rem : ℤ) = (((Nat.factorial m : ℤ) * x.u) % (x.v : ℤ))) ∧
    ((Nat.factorial m : ℤ) * x.u = P.partialNum * (x.v : ℤ) + (P.rem : ℤ)) ∧
    (P.partialNum = S.quot ∧ P.rem = S.rem) := by
  have h1 := ef11_mixedRadix_fd1_rem_eq_scaled_mod factorialAnchor x m
  have h2 := ef12_mixedRadix_fd2_exact_identity factorialAnchor x m
  have h3 := ef13_mixedRadix_fd3_eq_signedQR factorialAnchor x m
  rw [factorialAnchor_prod] at h1 h2 h3
  exact ⟨h1, h2, h3⟩
end

#print axioms ef01_signedQRPair_spec
#print axioms ef02_euclidean_scaleGcd_eq_gcd
#print axioms ef05_euclidean_unreduced_roundtrip
#print axioms ef06_convergent_unimodular_det
#print axioms ef07_convergent_terminal_scale_preservation
#print axioms ef08_convergent_terminal_coprime
#print axioms ef13_mixedRadix_fd3_eq_signedQR
#print axioms ef15_bridge_scale_cleared_identity
#print axioms ef18_anchor_terminates_iff_dvd
#print axioms ef19_factorial_always_terminates_at_kempner
#print axioms ef21_reciprocal_pair_readout
#print axioms ef22_reciprocal_pair_kempner_ceiling
#print axioms ef23_convergent_alternating_pincer_width
#print axioms ef24_quadratic_residual_invariance
#print axioms ef25_factorial_tail_pincer
#print axioms ef26_euclideanNatTail_fuel_eq_wf
#print axioms ef26b_euclideanFractionSig_fuel_eq_wf
#print axioms ef27_fractionView_euclidean_modes_eq
#print axioms ef28_factorial_fd_specialization

end ExactFlickerTheorem.Topologies.EuclideanFractionSignatures
