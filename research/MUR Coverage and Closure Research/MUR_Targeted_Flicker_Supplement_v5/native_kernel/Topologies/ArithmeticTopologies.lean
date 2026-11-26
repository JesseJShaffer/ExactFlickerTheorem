module

public import Topologies.PureBaseN
public import Topologies.AbsorbersNeutralElementsAndExclusions

set_option autoImplicit false

namespace ExactFlickerTheorem.Topologies.ArithmeticTopologies

@[expose] public section

/-- **New Comparative Geometric Procession Coordinate (`2026-10-05` §4):**
    `W(n) = 2 * (n + unitYV4 n)` comparing `X = n` directly against its LPF owner `Y = lpf(n)`. -/
def geometricProcessionW (n : ℕ) : ℕ :=
  2 * (n + Domains.PvenDomains.unitYV4 n)

/-- Combined 6-field comparative procession state `C(n) = (X, Y, Z, W, Ω, ω)` (`2026-10-05` §4). -/
structure CombinedGeometricState where
  X : ℕ
  Y : ℕ
  Z : ℕ
  W : ℕ
  bigOmegaV : ℕ
  smallOmegaU : ℕ
  deriving DecidableEq, Repr

def combinedGeometricStateOf (n : ℕ) : CombinedGeometricState :=
  { X := n
    Y := Domains.PvenDomains.unitYV4 n
    Z := Domains.PvenDomains.unitZV4 n
    W := geometricProcessionW n
    bigOmegaV := Domains.ExactExponentDomains_PrimeEx.bigOmega n
    smallOmegaU := Domains.ExactExponentDomains_PrimeEx.smallOmega n }

/-- Fixed-LPF `p` rail age / offset `R_p(n) = n - p^2` from rail birth `X = p^2` (`2026-10-05` §5.1). -/
def lpfRailAge (p n : ℕ) : ℕ := n - p * p

/-- Arithmetic progression clopen cylinder `AP(A, r) = {n : ℕ | n % A = r % A}` (`A ≥ 1`). -/
structure ArithmeticCylinder where
  modulus : ℕ
  phase : ℕ
  h_mod_pos : 1 ≤ modulus

def ArithmeticCylinder.carrier (C : ArithmeticCylinder) : Set ℕ :=
  {n : ℕ | n % C.modulus = C.phase % C.modulus}

def ArithmeticCylinder.memBool (C : ArithmeticCylinder) (n : ℕ) : Bool :=
  (n % C.modulus) == (C.phase % C.modulus)

/-- `T1`: Exact LPF recovery from `(X, W)` geometry: `W / 2 - X = lpf(X)`. -/
theorem t1_geometric_lpf_recovery (n : ℕ) :
    geometricProcessionW n - 2 * n = 2 * Domains.PvenDomains.unitYV4 n ∧
    geometricProcessionW n / 2 - n = Domains.PvenDomains.unitYV4 n := by
  unfold geometricProcessionW
  have hexp : 2 * (n + Domains.PvenDomains.unitYV4 n) =
      2 * n + 2 * Domains.PvenDomains.unitYV4 n := by ring
  refine ⟨?_, ?_⟩
  · rw [hexp, Nat.add_sub_cancel_left]
  · rw [Nat.mul_div_cancel_left _ (by linarith : 0 < 2), Nat.add_sub_cancel_left]

/-- `T2`: Fixed-LPF slope-`2` parallel rail theorem: `lpf(n) = p → W(n) = 2 * n + 2 * p`. -/
theorem t2_fixed_lpf_parallel_rail {n p : ℕ} (h_lpf : Domains.PvenDomains.unitYV4 n = p) :
    geometricProcessionW n = 2 * n + 2 * p := by
  unfold geometricProcessionW
  rw [h_lpf]
  ring

private theorem unitYV4_le_isqrtExec_of_composite {n : ℕ}
    (hn : 2 ≤ n) (h_comp : ¬ Nat.Prime n) :
    2 ≤ Domains.PvenDomains.unitYV4 n ∧
    Domains.PvenDomains.unitYV4 n ≤ Domains.NaturalNumbers.isqrtExec n := by
  have hne : (Domains.PvenDomains.detectionZeroSupport n).Nonempty :=
    (Domains.PvenDomains.c01_detectionZeroSupport_nonempty_iff_composite hn).mpr h_comp
  have hn_not1 : ¬ n ≤ 1 := by linarith
  have hy_eq : Domains.PvenDomains.unitYV4 n =
      (Domains.PvenDomains.detectionZeroSupport n).min' hne := by
    unfold Domains.PvenDomains.unitYV4
    simp only [hn_not1, hne, ↓reduceIte, ↓reduceDIte]
  have hmem := Finset.min'_mem (Domains.PvenDomains.detectionZeroSupport n) hne
  obtain ⟨hd2, hd_le, _⟩ := Domains.PvenDomains.mem_detectionZeroSupport_iff.mp hmem
  rw [hy_eq]
  exact ⟨hd2, hd_le⟩

/-- `T3`: LPF rail birth at prime square `p^2`: any composite `n ≥ 2` on the `p`-rail satisfies `p^2 ≤ n`, with `lpfRailAge p (p^2) = 0`. -/
theorem t3_lpf_rail_birth_at_prime_square {n p : ℕ}
    (hn : 2 ≤ n) (h_comp : ¬ Nat.Prime n) (h_lpf : Domains.PvenDomains.unitYV4 n = p) :
    p * p ≤ n ∧ p * p + lpfRailAge p n = n ∧ lpfRailAge p (p * p) = 0 := by
  obtain ⟨_, hy_le⟩ := unitYV4_le_isqrtExec_of_composite hn h_comp
  rw [h_lpf] at hy_le
  have hsq : p * p ≤ n :=
    (Nat.mul_le_mul hy_le hy_le).trans (Domains.NaturalNumbers.isqrtExec_spec n).1
  unfold lpfRailAge
  exact ⟨hsq, Nat.add_sub_of_le hsq, Nat.sub_self (p * p)⟩

/-- `T4`: Prime geometric line `W(p) = 4 * p` vs. Composite rail envelope `2n + 4 ≤ W(n) ≤ 2n + 2⌊√n⌋`. -/
theorem t4_prime_line_and_composite_envelope {n : ℕ} (hn : 2 ≤ n) :
    (Nat.Prime n → geometricProcessionW n = 4 * n) ∧
    (¬ Nat.Prime n →
      4 ≤ n ∧
      2 * n + 4 ≤ geometricProcessionW n ∧
      geometricProcessionW n ≤ 2 * n + 2 * Domains.NaturalNumbers.isqrtExec n) := by
  refine ⟨?_, ?_⟩
  · intro hp
    have hc04 := Domains.PvenDomains.c04_prime_iff_unit_terminal hn
    have hy : Domains.PvenDomains.unitYV4 n = n := hc04.2.1.mp (hc04.1.mp hp)
    unfold geometricProcessionW
    rw [hy]
    ring
  · intro h_comp
    obtain ⟨hy2, hy_le⟩ := unitYV4_le_isqrtExec_of_composite hn h_comp
    have hsq : Domains.PvenDomains.unitYV4 n * Domains.PvenDomains.unitYV4 n ≤ n :=
      (Nat.mul_le_mul hy_le hy_le).trans (Domains.NaturalNumbers.isqrtExec_spec n).1
    have h4 : 4 ≤ n := (Nat.mul_le_mul hy2 hy2).trans hsq
    unfold geometricProcessionW
    refine ⟨h4, by linarith, by linarith⟩

end

end ExactFlickerTheorem.Topologies.ArithmeticTopologies
