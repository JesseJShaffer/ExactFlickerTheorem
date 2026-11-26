module

public import ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers

set_option autoImplicit false

namespace ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx

@[expose] public section

/-- Ascending prime support `p_1 < p_2 < ... < p_t` (`LPF(n) = p_1`, `GPF(n) = p_t`). -/
def primeSupportFinset (n : ℕ) : Finset ℕ :=
  Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport n

/-- Canonical source-subscript entry `(p_i, e_i, τ(e_i), a_i, b_i, c_i)` (`ExactExtract.md` Part 3 §6 `Spec(N)`). -/
structure CanonicalSourceRow where
  prime : ℕ
  exp : ℕ
  localSpecies : PrimeExDefinitions.LocalPrimeExSpecies
  linA : ℕ
  sqB : ℕ
  cbC : ℕ
  deriving DecidableEq, Repr

/-- LPF-ascending `lpfExactSignature` and GPF-descending `gpfExactSignature` (`5UP_ExactSpecies_Indexed_RSC` §1). -/
def lpfExactSignature (n : ℕ) : List CanonicalSourceRow :=
  ((primeSupportFinset n).sort (· ≤ ·)).map (fun p =>
    let e := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p
    { prime := p
      exp := e
      localSpecies := PrimeExDefinitions.classifyLocalExponent e
      linA := PrimeExDefinitions.linExp e
      sqB := PrimeExDefinitions.sqExp e
      cbC := PrimeExDefinitions.cbExp e })

def gpfExactSignature (n : ℕ) : List CanonicalSourceRow :=
  (lpfExactSignature n).reverse

structure DehydratedPrimeEx (n : ℕ) where
  support : Finset ℕ
  linMap : ℕ → ℕ
  sqMap : ℕ → ℕ
  cbMap : ℕ → ℕ

def dehydrateNat (n : ℕ) : DehydratedPrimeEx n :=
  { support := primeSupportFinset n
    linMap := fun p => PrimeExDefinitions.linExp (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)
    sqMap := fun p => PrimeExDefinitions.sqExp (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)
    cbMap := fun p => PrimeExDefinitions.cbExp (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) }

theorem lpfExactSignature_unique_history_free {a b : ℕ} (_ha : 1 ≤ a) (_hb : 1 ≤ b) :
    lpfExactSignature (a * b) = lpfExactSignature (b * a) ∧
    lpfExactSignature (7 ^ 4 * 7 ^ 3) = lpfExactSignature (7 ^ 7) := by
  refine ⟨by rw [mul_comm], ?_⟩
  have hpow : (7 : ℕ) ^ 4 * 7 ^ 3 = 7 ^ 7 := by norm_num
  rw [hpow]

theorem dehydrateNat_exponent_sum_eq_eDepthExec (n p : ℕ) :
    (dehydrateNat n).linMap p + 2 * (dehydrateNat n).sqMap p + 3 * (dehydrateNat n).cbMap p =
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p :=
  (PrimeExDefinitions.local_primeEx_reconstruct_and_exclusivity
    (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)).1

end

end ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx
