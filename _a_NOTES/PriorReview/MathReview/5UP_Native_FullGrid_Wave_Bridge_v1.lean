/-!
# 5UP Native Full-Modular-Grid / Anchored-Wave Interface, v1

ADDITIVE RESEARCH SOURCE — NOT HOST COMPILED OR INSTALLED.

Purpose: represent both native coordinate systems without replacing existing
Track A, Track BC, Track F, or V71 definitions.  The validated kernel adapter
must prove the equivalences in the companion handoff.

Source basis: 5UP_Modular_Wave_Shears_Rays_Flicker_Reference (Oct 3),
STEP1_SPEC (prefix-conditioned wave), 5UP_NextPrime_Cycle... (Oct 7),
and TrackA exact-prefix/flicker source custody reviews (Oct 16).
-/
import Mathlib

namespace FiveUP.NativeGridWaveDraft

/-- A point in the full modular lattice. Zero modulus is not a valid signature
fiber; use `GridCell.valid` when interpreting it arithmetically. -/
structure GridCell where
  x : ℕ
  modulus : ℕ
  deriving DecidableEq, Repr

/-- The Full Modular Signature retains quotient *and* remainder. -/
def fullSignature (x m : ℕ) : ℕ × ℕ := (x / m, x % m)

/-- This is an FMS grid cell only when its modulus is in the chosen range. -/
def GridCell.valid (g : GridCell) : Prop := 2 ≤ g.modulus

/-- The Prime Modular Signature is a restriction of the same FMS grid. -/
def primeSignature (x m : ℕ) : Option (ℕ × ℕ) :=
  if Nat.Prime m then some (fullSignature x m) else none

/-- Directional movement changes *coordinates*; `fullSignature` is recomputed
at the target. In particular these are not residue-only transformations. -/
def gridRight (g : GridCell) : GridCell := ⟨g.x, g.modulus + 1⟩
def gridLeft  (g : GridCell) : GridCell := ⟨g.x, g.modulus - 1⟩
def gridDown  (g : GridCell) : GridCell := ⟨g.x + 1, g.modulus⟩
def gridUp    (g : GridCell) : GridCell := ⟨g.x - 1, g.modulus⟩
def gridDownRight (g : GridCell) : GridCell := gridDown (gridRight g)

/-- Full lower-modulus zero-phase lighthouse. -/
def factorialAnchor (N : ℕ) : ℕ := N.factorial

/-- The lower prime-indexed periodic skeleton, including each prime once. -/
def primorialCore (N : ℕ) : ℕ :=
  ∏ p ∈ Finset.Icc 2 N, if Nat.Prime p then p else 1

/-- Factorial multiplicity of the primorial pattern; the exact bridge will use
and prove `primorialCore N ∣ factorialAnchor N`. -/
def gamma (N : ℕ) : ℕ := factorialAnchor N / primorialCore N

/-- The physical predecessor segment at the anchor. -/
def prefixSet (N : ℕ) : Set ℕ :=
  {r | r < factorialAnchor N}

/-- A structural permission predicate, not a primality predicate. -/
def prefixSafe (N r : ℕ) : Prop :=
  Nat.Coprime r (primorialCore N)

/-- A point of WaveSet j, represented in the full factorial relative interval. -/
def waveSet (N j : ℕ) : Set ℕ :=
  {x | j * factorialAnchor N ≤ x ∧
       x < (j + 1) * factorialAnchor N}

/-- Decomposition into wave index j, primorial copy c, and residue r. -/
structure WaveCell (N : ℕ) where
  segment : ℕ
  copy : ℕ
  residue : ℕ
  copy_lt : copy < gamma N
  residue_lt : residue < primorialCore N

/-- Physical absolute integer coordinate of a WaveCell. -/
def waveValue (N : ℕ) (w : WaveCell N) : ℕ :=
  w.segment * factorialAnchor N +
    w.copy * primorialCore N + w.residue

/-- Embeds the full wave point in any modulus fiber of the full grid. -/
def waveToGrid (N : ℕ) (w : WaveCell N) (m : ℕ) : GridCell :=
  ⟨waveValue N w, m⟩

/-- The exact quotient/remainder state of the embedded wave point. -/
def waveSignature (N : ℕ) (w : WaveCell N) (m : ℕ) : ℕ × ℕ :=
  fullSignature (waveToGrid N w m).x m

/-- A wave cell is structurally admissible exactly according to its primorial
residue; this does NOT imply it realizes a prime. -/
def wavePrefixSafe (N : ℕ) (w : WaveCell N) : Prop :=
  prefixSafe N w.residue

/-- The actual prime bitmap is deliberately separate from the Prefix mask. -/
def wavePrimeRealized (N : ℕ) (w : WaveCell N) : Prop :=
  Nat.Prime (waveValue N w)

/-- A raw higher-prime strike; proper first ownership is a *different* object. -/
def rawHigherStrike (N : ℕ) (w : WaveCell N) (q : ℕ) : Prop :=
  Nat.Prime q ∧ N < q ∧ q ∣ waveValue N w

/-- First ownership enforces properness and excludes all smaller prime owners. -/
def firstOwner (x q : ℕ) : Prop :=
  Nat.Prime q ∧ q * q ≤ x ∧ q ∣ x ∧
    ∀ p, Nat.Prime p → p < q → ¬ p ∣ x

/-- The next external prime (the least prime strictly larger than the Prefix
cutoff) is a predicate here so its native definition can be reused. -/
def nextPrimeLayer (N p : ℕ) : Prop :=
  Nat.Prime p ∧ N < p ∧
    ∀ q, Nat.Prime q → N < q → p ≤ q

/-- The next-prime phase relation on the *full factorial slot*, not a reduced
primorial residue with all `copy` information discarded. -/
def nextPrimeStrike (N p j u : ℕ) : Prop :=
  nextPrimeLayer N p ∧ u < factorialAnchor N ∧
    p ∣ j * factorialAnchor N + u

/-- The two elementary factorial refinement branches are kept distinct. -/
def isNewPrimeStep (N : ℕ) : Prop := Nat.Prime (N + 1)
def isCompositeStep (N : ℕ) : Prop :=
  1 < N + 1 ∧ ¬ Nat.Prime (N + 1)

/-- Goldbach reflected physical endpoint pair. We retain the input bound in
`physicalPair`, since subtraction on Nat is truncated outside it. -/
def reflectedPair (E x : ℕ) : ℕ × ℕ := (x, E - x)
def physicalPair (E x : ℕ) : Prop := 3 ≤ x ∧ x ≤ E / 2

/-- Structural MUR conditionality is distinct from actual prime witnesses. -/
def pairedPrefixSafe (N E x : ℕ) : Prop :=
  physicalPair E x ∧ prefixSafe N x ∧ prefixSafe N (E - x)

def pairedPrimeWitness (E x : ℕ) : Prop :=
  physicalPair E x ∧ Nat.Prime x ∧ Nat.Prime (E - x)

/-- Direct syntax-level projection facts. -/
theorem fullSignature_quotient (x m : ℕ) :
    (fullSignature x m).1 = x / m := rfl

theorem fullSignature_remainder (x m : ℕ) :
    (fullSignature x m).2 = x % m := rfl

theorem waveSignature_matches_grid (N : ℕ) (w : WaveCell N) (m : ℕ) :
    waveSignature N w m = fullSignature (waveValue N w) m := rfl

theorem downRight_coordinates (g : GridCell) :
    (gridDownRight g).x = g.x + 1 ∧
    (gridDownRight g).modulus = g.modulus + 1 := by
  constructor <;> rfl

/-- Remaining important nontrivial bridges are listed in the MD handoff, NOT
invented here as axioms. In particular:
  * primorialCore N divides factorialAnchor N;
  * waveCell decomposition and uniqueness;
  * waveSet membership and FMS quotient transfer for every m ∣ N!;
  * primality vs prefix inclusion and physical self-prime exceptions;
  * prime/composite N+1 refinement, next-prime raw phase and first-owner cases;
  * paired MUR embedding and native TrackA/TrackBC/V71 equivalence;
  * exact signed flicker and inherited/frontier OMC transfer.
-/

end FiveUP.NativeGridWaveDraft
