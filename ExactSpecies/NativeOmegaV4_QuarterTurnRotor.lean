module

public import Topologies.Domains.SignedIntegerDomains
public import Topologies.SignedModularSignatures
public import ExactSpecies.RSC_canonicalDefinitions
public import ExactSpecies.PseudoExactSpeciesDefinitions
public import ExactSpecies.SixRail_EvenSpecies
public import ExactSpecies.SignedPseudoRSC_AbsorberBridge
public import ExactSpecies.SignedPvenDefinitions

set_option autoImplicit false

namespace ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
  (SignedNatPoint GaussInt gaussI gaussNormSq gaussI_sq gaussI_pow_four gaussNormSq_mul
   gauss_mul_re gauss_mul_im gauss_neg_re gauss_neg_im gauss_one_re gauss_one_im)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (primeDivisorSupport eDepthExec eDepthExec_spec eDepthExec_mul mem_primeDivisorSupport_iff)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions
  (IndexedRSC5Tuple indexedRSC5Of indexedRSC5_omega_and_bigOmega_conservation)
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions
  (ExactSpecies14 classify5Tuple exactSpeciesOf)
open ExactFlickerTheorem.ExactSpecies.PseudoExactSpeciesDefinitions
  (PseudoSpecies9 TriadicOccupancy8 presenceCoarse9Of triadicOccupancy8Of)
open ExactFlickerTheorem.ExactSpecies.SixRail_EvenSpecies
  (DyadicChiral6 OddCoreClass6 classifyEven36Cell)
open ExactFlickerTheorem.ExactSpecies.SignedPseudoRSC_AbsorberBridge
  (GaussCanonicalRSC evalGaussRSC mkNegPseudoPrimeRSC neg_pseudosquare_forces_pure_imag_sAmp)

-- ============================================================================
-- SECTION 1: NATIVE OMEGA v4.0 TYPES, QUARTER-TURN ROTOR & CROSSWALK ADAPTERS
-- ============================================================================

/-- Historical 5UP distinct-prime count `omega5UP` backed by PrimeEX `#003`. -/
def omega5UP (n : Nat) : Nat :=
  Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega n

/-- Historical 5UP prime-multiplicity count `bigOmega5UP` backed by PrimeEX `#003`. -/
def bigOmega5UP (n : Nat) : Nat :=
  Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n

/-- Signed magnitude-invariant `omega5UP` on `Int` (`!0` maps to `0`). -/
def signedOmega5UP (x : Int) : Nat := omega5UP x.natAbs

/-- Signed magnitude-invariant `bigOmega5UP` on `Int` (`!0` maps to `0`). -/
def signedBigOmega5UP (x : Int) : Nat := bigOmega5UP x.natAbs

/-- Four-phase classification of `bigOmega5UP n % 4` driving the `GaussInt` quarter-turn rotor. -/
inductive OmegaQuarterPhase : Type
  | turnZeroPosReal  : OmegaQuarterPhase
  | turnOnePosImag   : OmegaQuarterPhase
  | turnTwoNegReal   : OmegaQuarterPhase
  | turnThreeNegImag : OmegaQuarterPhase
  deriving DecidableEq, Repr

/-- Evaluates the quarter-phase tag from `m % 4`. -/
def omegaQuarterPhaseOf (m : Nat) : OmegaQuarterPhase :=
  match m % 4 with
  | 0 => .turnZeroPosReal
  | 1 => .turnOnePosImag
  | 2 => .turnTwoNegReal
  | _ => .turnThreeNegImag

/-- Negative-grid homogeneous realizability classification across `!0`. -/
inductive NegGridRealizability : Type
  | bangZeroOrigin         : NegGridRealizability
  | signedUnit             : NegGridRealizability
  | posTargetRay           : NegGridRealizability
  | negHomogeneousOddOmega : NegGridRealizability
  | negImaginaryForcedEven : NegGridRealizability
  deriving DecidableEq, Repr

/-- Core Quarter-Turn Rotor: one +90-degree `GaussInt` turn per prime contribution (unique or not). -/
def omegaQuarterTurnRotor (bigOmegaVal : Nat) : GaussInt :=
  gaussI ^ bigOmegaVal

/-- Triadic Rotor Formula directly from IndexedRSC counts `(k, squareBlockDepth, l)`. -/
def triadicIndexedRotor (k squareBlockDepth l : Nat) : GaussInt :=
  (gaussI ^ k) * ((-1 : GaussInt) ^ squareBlockDepth) * ((-gaussI) ^ l)

/-- Classifies signed coordinate `x : Int` for homogeneous negative-grid realizability. -/
def negGridRealizabilityOf (x : Int) : NegGridRealizability :=
  if x = 0 then
    .bangZeroOrigin
  else if x.natAbs = 1 then
    .signedUnit
  else if 0 < x then
    .posTargetRay
  else if bigOmega5UP x.natAbs % 2 = 1 then
    .negHomogeneousOddOmega
  else
    .negImaginaryForcedEven

/-- Authoritative Native Omega v4.0 Indexed RSC record extending `IndexedRSC5Tuple` with rotor state. -/
structure IndexedRSCV4 where
  pCountK          : Nat
  sqCountJ         : Nat
  cubeCountL       : Nat
  sharedCount      : Nat
  sqOnlyCount      : Nat
  pureCubeCount    : Nat
  squareBlockDepth : Nat
  primeSupportCnt  : Nat
  totalBigOmega    : Nat
  quarterPhase     : OmegaQuarterPhase
  rotorVal         : GaussInt
  deriving DecidableEq, Repr

/-- Builds `IndexedRSCV4` from the single PrimeEX exact-depth ledger on `n : Nat`. -/
def indexedRSCV4Of (n : Nat) : IndexedRSCV4 :=
  let I := indexedRSC5Of n
  let bo := bigOmega5UP n
  { pCountK          := I.k
    sqCountJ         := I.j
    cubeCountL       := I.ell
    sharedCount      := I.s
    sqOnlyCount      := I.j0
    pureCubeCount    := I.c0
    squareBlockDepth := I.B
    primeSupportCnt  := omega5UP n
    totalBigOmega    := bo
    quarterPhase     := omegaQuarterPhaseOf bo
    rotorVal         := omegaQuarterTurnRotor bo }

/-- Signed Native Omega v4.0 carrier view uniting `!0`, `GaussCanonicalRSC`, and `IndexedRSCV4`. -/
structure SignedNativeOmegaV4View where
  coord         : Int
  point         : SignedNatPoint
  gaussRSC      : GaussCanonicalRSC
  absorberCoreA : Nat
  absorberShellB : Nat
  index         : IndexedRSCV4
  negGridStatus : NegGridRealizability
  deriving DecidableEq, Repr

/-- Profile certificate envelope preserving v3.0 strict Certified / Partial / Exceptional split. -/
inductive SignedDecomposerResult : Type
  | bangZeroExceptional : SignedDecomposerResult
  | signedUnitMonad     : Int -> SignedDecomposerResult
  | certifiedComplete   : SignedNativeOmegaV4View -> SignedDecomposerResult
  | partialUnresolved   :
      Int -> List (Prod Nat Nat) -> Nat -> GaussInt -> SignedDecomposerResult
  deriving Repr

/-- Unified v3.0 -> v4.0 crosswalk projection bundle from a single PrimeEX ledger. -/
structure CrosswalkAdaptersV4 where
  fine14       : ExactSpecies14
  coarse9      : PseudoSpecies9
  triadic8     : TriadicOccupancy8
  even36       : Prod DyadicChiral6 OddCoreClass6
  quarterPhase : OmegaQuarterPhase
  rotorVal     : GaussInt
  deriving DecidableEq, Repr

/-- Computes all preserved v3.0 crosswalk adapters alongside v4.0 rotor phase on `n : Nat`. -/
def crosswalkAdaptersOf (n : Nat) : CrosswalkAdaptersV4 :=
  let I := indexedRSC5Of n
  let bo := bigOmega5UP n
  { fine14       := classify5Tuple I
    coarse9      := presenceCoarse9Of I
    triadic8     := triadicOccupancy8Of I
    even36       := classifyEven36Cell n
    quarterPhase := omegaQuarterPhaseOf bo
    rotorVal     := omegaQuarterTurnRotor bo }

-- ============================================================================
-- SECTION 2: `bigOmega5UP` COMPLETE ADDITIVITY & ROTOR LAWS (`V4-Q01` -- `V4-Q05`)
-- ============================================================================

private theorem eDepthExec_eq_zero_of_not_dvd {n p : Nat} (hn : 1 <= n) (hp : 2 <= p)
    (hnd : Not (Dvd.dvd p n)) : eDepthExec n p = 0 := by
  have hd := (eDepthExec_spec hn hp).1
  cases he : eDepthExec n p with
  | zero => rfl
  | succ k =>
    rw [he] at hd
    have hp_dvd : Dvd.dvd p n := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero k)) hd
    exact False.elim (hnd hp_dvd)

private theorem bigOmega5UP_prime_eq_one {p : Nat} (hp : Nat.Prime p) :
    bigOmega5UP p = 1 := by
  have hsupp : primeDivisorSupport p = {p} := by
    ext q
    rw [mem_primeDivisorSupport_iff hp.pos, Finset.mem_singleton]
    exact Iff.intro (fun h => (Nat.prime_dvd_prime_iff_eq h.1 hp).mp h.2)
      (fun h => by rw [h]; exact And.intro hp (dvd_refl p))
  have hspec := eDepthExec_spec hp.pos hp.two_le
  have he_pos : 1 <= eDepthExec p p := by
    by_contra h0
    have hz : eDepthExec p p = 0 := Nat.eq_zero_of_not_pos h0
    have hn := hspec.2
    rw [hz, zero_add, pow_one] at hn
    exact hn (dvd_refl p)
  have he_le1 : eDepthExec p p <= 1 := by
    by_contra hgt
    have h2 : 2 <= eDepthExec p p := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    have hsq_dvd : Dvd.dvd (p ^ 2) p := dvd_trans (Nat.pow_dvd_pow p h2) hspec.1
    have hle := Nat.le_of_dvd hp.pos hsq_dvd
    have hp2 : 2 <= p := hp.two_le
    nlinarith
  have he1 : eDepthExec p p = 1 := le_antisymm he_le1 he_pos
  unfold bigOmega5UP Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega
  rw [hsupp, Finset.sum_singleton, he1]

/-- Complete additivity of `bigOmega5UP` on positive integers `m, n >= 1`. -/
theorem bigOmega5UP_mul {m n : Nat} (hm : 1 <= m) (hn : 1 <= n) :
    bigOmega5UP (m * n) = bigOmega5UP m + bigOmega5UP n := by
  have hmn : 1 <= m * n := Nat.mul_pos hm hn
  have hsub_m : primeDivisorSupport m <= primeDivisorSupport (m * n) := by
    intro p hp
    have h := (mem_primeDivisorSupport_iff hm).mp hp
    exact (mem_primeDivisorSupport_iff hmn).mpr (And.intro h.1 (dvd_mul_of_dvd_left h.2 n))
  have hsub_n : primeDivisorSupport n <= primeDivisorSupport (m * n) := by
    intro p hp
    have h := (mem_primeDivisorSupport_iff hn).mp hp
    exact (mem_primeDivisorSupport_iff hmn).mpr (And.intro h.1 (dvd_mul_of_dvd_right h.2 m))
  have hsum_m :
      Finset.sum (primeDivisorSupport (m * n)) (fun p => eDepthExec m p) =
        Finset.sum (primeDivisorSupport m) (fun p => eDepthExec m p) := by
    symm
    refine Finset.sum_subset hsub_m fun p hp_mn hp_not => ?_
    have hpr : Nat.Prime p := ((mem_primeDivisorSupport_iff hmn).mp hp_mn).1
    have hnd : Not (Dvd.dvd p m) := fun hd =>
      hp_not ((mem_primeDivisorSupport_iff hm).mpr (And.intro hpr hd))
    exact eDepthExec_eq_zero_of_not_dvd hm hpr.two_le hnd
  have hsum_n :
      Finset.sum (primeDivisorSupport (m * n)) (fun p => eDepthExec n p) =
        Finset.sum (primeDivisorSupport n) (fun p => eDepthExec n p) := by
    symm
    refine Finset.sum_subset hsub_n fun p hp_mn hp_not => ?_
    have hpr : Nat.Prime p := ((mem_primeDivisorSupport_iff hmn).mp hp_mn).1
    have hnd : Not (Dvd.dvd p n) := fun hd =>
      hp_not ((mem_primeDivisorSupport_iff hn).mpr (And.intro hpr hd))
    exact eDepthExec_eq_zero_of_not_dvd hn hpr.two_le hnd
  unfold bigOmega5UP Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega
  have hcongr :
      Finset.sum (primeDivisorSupport (m * n)) (fun p => eDepthExec (m * n) p) =
        Finset.sum (primeDivisorSupport (m * n)) (fun p => eDepthExec m p + eDepthExec n p) := by
    refine Finset.sum_congr rfl fun p hp_mn => ?_
    have hpr : Nat.Prime p := ((mem_primeDivisorSupport_iff hmn).mp hp_mn).1
    exact eDepthExec_mul hm hn hpr
  rw [hcongr, Finset.sum_add_distrib, hsum_m, hsum_n]

/-- **`V4-Q01`:** Additive homomorphism law of the Omega Quarter-Turn Rotor. -/
theorem omegaQuarterTurnRotor_add (a b : Nat) :
    omegaQuarterTurnRotor (a + b) = omegaQuarterTurnRotor a * omegaQuarterTurnRotor b := by
  unfold omegaQuarterTurnRotor
  exact pow_add gaussI a b

/-- **`V4-Q02`:** Complete multiplicativity of `omegaQuarterTurnRotor (bigOmega5UP n)` on `m, n >= 1`. -/
theorem omegaQuarterTurnRotor_mul_mag {m n : Nat} (hm : 1 <= m) (hn : 1 <= n) :
    omegaQuarterTurnRotor (bigOmega5UP (m * n)) =
      omegaQuarterTurnRotor (bigOmega5UP m) * omegaQuarterTurnRotor (bigOmega5UP n) := by
  rw [bigOmega5UP_mul hm hn, omegaQuarterTurnRotor_add]

/-- **`V4-Q03`:** Triadic Indexed RSC Rotor Factorization
    `gaussI^(bigOmega5UP n) = gaussI^k * (-1)^B * (-gaussI)^l` from `#026` conservation. -/
theorem omegaQuarterTurnRotor_eq_triadicIndexedRotor {n : Nat} (hn : 1 <= n) :
    let I := indexedRSC5Of n
    omegaQuarterTurnRotor (bigOmega5UP n) = triadicIndexedRotor I.k I.B I.ell := by
  dsimp only
  set I := indexedRSC5Of n
  have hcons := (indexedRSC5_omega_and_bigOmega_conservation hn).2.2.2.2.2.2
  have hbo : bigOmega5UP n = I.k + 2 * I.B + 3 * I.ell := hcons.symm
  have hsq : gaussI ^ 2 = (-1 : GaussInt) := by
    rw [pow_two]; exact gaussI_sq
  have hcb : gaussI ^ 3 = -gaussI := by
    calc
      gaussI ^ 3 = gaussI ^ 2 * gaussI := by ring
      _ = (-1 : GaussInt) * gaussI := by rw [hsq]
      _ = -gaussI := by ring
  unfold omegaQuarterTurnRotor triadicIndexedRotor
  rw [hbo, pow_add, pow_add, pow_mul, pow_mul, hsq, hcb]

/-- **`V4-Q04`:** Unit-circle norm lock `gaussNormSq (omegaQuarterTurnRotor m) = 1`. -/
theorem omegaQuarterTurnRotor_normSq_eq_one (m : Nat) :
    gaussNormSq (omegaQuarterTurnRotor m) = 1 := by
  induction m with
  | zero =>
    unfold omegaQuarterTurnRotor gaussNormSq
    norm_num [pow_zero]
  | succ k ih =>
    unfold omegaQuarterTurnRotor at ih
    unfold omegaQuarterTurnRotor
    rw [pow_succ, gaussNormSq_mul, ih]
    have hi : gaussNormSq gaussI = 1 := by unfold gaussNormSq gaussI; norm_num
    rw [hi, mul_one]

/-- **`V4-Q05`:** Exact period-4 closure `omegaQuarterTurnRotor (m + 4) = omegaQuarterTurnRotor m`. -/
theorem omegaQuarterTurnRotor_period_four (m : Nat) :
    omegaQuarterTurnRotor (m + 4) = omegaQuarterTurnRotor m := by
  rw [omegaQuarterTurnRotor_add]
  unfold omegaQuarterTurnRotor
  rw [gaussI_pow_four, mul_one]

/-- **Astra Correction 1 (Exact Liouville Square Identity & Mod-4 Coordinate Table):**
    1. `R^2 = ((-1)^m, 0)` (Liouville sign is `R^2`, NOT `Re(R)`!).
    2. Explicit 4-phase values: `m % 4 = 0 -> (+1, 0)`, `1 -> (0, +1)`, `2 -> (-1, 0)`, `3 -> (0, -1)`.
    3. Even depths (`m % 2 = 0`): `R.im = 0` (`(+1, 0)` at `0 mod 4`, `(-1, 0)` at `2 mod 4`).
    4. Odd depths (`m % 2 = 1`, including all primes): `R.re = 0`. -/
theorem omegaQuarterTurnRotor_sq_eq_liouville_and_mod4 (m : Nat) :
    omegaQuarterTurnRotor m * omegaQuarterTurnRotor m = GaussInt.mk ((-1 : Int) ^ m) 0 /\
    (m % 4 = 0 -> omegaQuarterTurnRotor m = GaussInt.mk 1 0) /\
    (m % 4 = 1 -> omegaQuarterTurnRotor m = GaussInt.mk 0 1) /\
    (m % 4 = 2 -> omegaQuarterTurnRotor m = GaussInt.mk (-1) 0) /\
    (m % 4 = 3 -> omegaQuarterTurnRotor m = GaussInt.mk 0 (-1)) /\
    (m % 2 = 0 -> (omegaQuarterTurnRotor m).im = 0) /\
    (m % 2 = 1 -> (omegaQuarterTurnRotor m).re = 0) := by
  have hsq : omegaQuarterTurnRotor m * omegaQuarterTurnRotor m = GaussInt.mk ((-1 : Int) ^ m) 0 := by
    induction m with
    | zero =>
      unfold omegaQuarterTurnRotor
      ext <;> simp [pow_zero]
    | succ k ih =>
      unfold omegaQuarterTurnRotor at ih
      unfold omegaQuarterTurnRotor
      have hstep : gaussI ^ (k + 1) * gaussI ^ (k + 1) =
          (gaussI ^ k * gaussI ^ k) * (gaussI * gaussI) := by ring
      rw [hstep, ih, gaussI_sq, pow_succ]
      ext
      . simp only [gauss_mul_re, gauss_neg_re, gauss_neg_im, gauss_one_re, gauss_one_im]
        ring
      . simp only [gauss_mul_im, gauss_neg_re, gauss_neg_im, gauss_one_re, gauss_one_im]
        ring
  have hred : omegaQuarterTurnRotor m = omegaQuarterTurnRotor (m % 4) := by
    have hdiv : 4 * (m / 4) + m % 4 = m := Nat.div_add_mod m 4
    have hpow4 : omegaQuarterTurnRotor (4 * (m / 4)) = 1 := by
      unfold omegaQuarterTurnRotor
      rw [pow_mul, gaussI_pow_four, one_pow]
    calc
      omegaQuarterTurnRotor m = omegaQuarterTurnRotor (4 * (m / 4) + m % 4) := by rw [hdiv]
      _ = omegaQuarterTurnRotor (4 * (m / 4)) * omegaQuarterTurnRotor (m % 4) :=
            omegaQuarterTurnRotor_add _ _
      _ = 1 * omegaQuarterTurnRotor (m % 4) := by rw [hpow4]
      _ = omegaQuarterTurnRotor (m % 4) := one_mul _
  have h0 : m % 4 = 0 -> omegaQuarterTurnRotor m = GaussInt.mk 1 0 := fun hr => by
    rw [hred, hr]; rfl
  have h1 : m % 4 = 1 -> omegaQuarterTurnRotor m = GaussInt.mk 0 1 := fun hr => by
    rw [hred, hr]; unfold omegaQuarterTurnRotor; rw [pow_one]; rfl
  have h2 : m % 4 = 2 -> omegaQuarterTurnRotor m = GaussInt.mk (-1) 0 := fun hr => by
    rw [hred, hr]; unfold omegaQuarterTurnRotor; rw [pow_two, gaussI_sq]; rfl
  have h3 : m % 4 = 3 -> omegaQuarterTurnRotor m = GaussInt.mk 0 (-1) := fun hr => by
    rw [hred, hr]; unfold omegaQuarterTurnRotor
    rw [show (3 : Nat) = 2 + 1 from rfl, pow_add, pow_two, pow_one, gaussI_sq]
    ext <;> simp [gaussI]
  have hlt4 : m % 4 < 4 := Nat.mod_lt m (by norm_num)
  have hmod24 : (m % 4) % 2 = m % 2 := Nat.mod_mod_of_dvd m (by norm_num : Dvd.dvd 2 4)
  have hcases : m % 4 = 0 \/ m % 4 = 1 \/ m % 4 = 2 \/ m % 4 = 3 := by
    match hr : m % 4 with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr (Or.inl rfl)
    | 2 => exact Or.inr (Or.inr (Or.inl rfl))
    | 3 => exact Or.inr (Or.inr (Or.inr rfl))
    | k + 4 => rw [hr] at hlt4; linarith
  have heven : m % 2 = 0 -> (omegaQuarterTurnRotor m).im = 0 := fun hm2 => by
    rcases hcases with r | r | r | r
    . rw [h0 r]
    . rw [r, hm2] at hmod24; norm_num at hmod24
    . rw [h2 r]
    . rw [r, hm2] at hmod24; norm_num at hmod24
  have hodd : m % 2 = 1 -> (omegaQuarterTurnRotor m).re = 0 := fun hm2 => by
    rcases hcases with r | r | r | r
    . rw [r, hm2] at hmod24; norm_num at hmod24
    . rw [h1 r]
    . rw [r, hm2] at hmod24; norm_num at hmod24
    . rw [h3 r]
  exact And.intro hsq (And.intro h0 (And.intro h1 (And.intro h2
    (And.intro h3 (And.intro heven hodd)))))

-- ============================================================================
-- SECTION 3: NEGATIVE-GRID REALIZABILITY (`V4-N01` -- `V4-N03`) & COFACTOR TURN (`V4-L01`)
-- ============================================================================

private theorem list_prod_neg_natCast (fs : List Nat) :
    (List.map (fun q : Nat => -(q : Int)) fs).prod = (-1 : Int) ^ fs.length * (fs.prod : Int) := by
  induction fs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_mul, ih, pow_succ]
    ring

private theorem neg_one_pow_eq_neg_one_iff (m : Nat) :
    (-1 : Int) ^ m = -1 <-> m % 2 = 1 := by
  have hdiv : 2 * (m / 2) + m % 2 = m := Nat.div_add_mod m 2
  have hpow : (-1 : Int) ^ m = (-1 : Int) ^ (m % 2) := by
    calc
      (-1 : Int) ^ m = (-1 : Int) ^ (2 * (m / 2) + m % 2) := by rw [hdiv]
      _ = ((-1 : Int) ^ 2) ^ (m / 2) * (-1 : Int) ^ (m % 2) := by rw [pow_add, pow_mul]
      _ = (-1 : Int) ^ (m % 2) := by norm_num
  rw [hpow]
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  . rw [h0]; norm_num
  . rw [h1]; norm_num

/-- **`V4-N01` (Negative-Grid Homogeneous Realizability Law):**
    For `n >= 2` and any prime-factor list `fs` of length `bigOmega5UP n` with `fs.prod = n`,
    the homogeneous negative product `prod (-q_r)` equals `-n` if and only if `bigOmega5UP n` is odd. -/
theorem neg_grid_homogeneous_iff_odd_bigOmega {n : Nat} (hn : 2 <= n) (fs : List Nat)
    (hprod : fs.prod = n) (hlen : fs.length = bigOmega5UP n) :
    (List.map (fun q : Nat => -(q : Int)) fs).prod = -(n : Int) <-> bigOmega5UP n % 2 = 1 := by
  rw [list_prod_neg_natCast, hprod, hlen]
  have hn_pos : (0 : Int) < (n : Int) := Int.natCast_pos.mpr (by linarith)
  apply Iff.intro
  . intro heq
    have h1 : (-1 : Int) ^ bigOmega5UP n = -1 := by
      rcases Nat.mod_two_eq_zero_or_one (bigOmega5UP n) with h0 | hodd
      . have hdiv : 2 * (bigOmega5UP n / 2) + bigOmega5UP n % 2 = bigOmega5UP n :=
          Nat.div_add_mod (bigOmega5UP n) 2
        have hp1 : (-1 : Int) ^ bigOmega5UP n = 1 := by
          rw [<- hdiv, h0, add_zero, pow_mul]; norm_num
        rw [hp1] at heq; linarith
      . exact (neg_one_pow_eq_neg_one_iff (bigOmega5UP n)).mpr hodd
    exact (neg_one_pow_eq_neg_one_iff (bigOmega5UP n)).mp h1
  . intro hodd
    have h1 : (-1 : Int) ^ bigOmega5UP n = -1 := (neg_one_pow_eq_neg_one_iff (bigOmega5UP n)).mpr hodd
    rw [h1]; ring

/-- **`V4-N02` (Negative Semiprime Quotient Exit & Dual `i`-Turn Restoration, e.g. `-15`):**
    Dividing `-p*q` by `-p` exits the negative grid to `+q > 0`, whereas `(i*p)*(i*q) = (-p*q, 0)`. -/
theorem neg_semiprime_quotient_exits_neg_grid {p q : Nat} (hp : Nat.Prime p) (hq : Nat.Prime q) :
    (-((p * q : Nat) : Int)) / (-(p : Int)) = (q : Int) /\
    (0 : Int) < (q : Int) /\
    GaussInt.mk 0 (p : Int) * GaussInt.mk 0 (q : Int) =
      GaussInt.mk (-((p * q : Nat) : Int)) 0 := by
  have hp_ne : Ne (-(p : Int)) 0 := neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hp.ne_zero)
  have hmul : (-((p * q : Nat) : Int)) = (q : Int) * (-(p : Int)) := by push_cast; ring
  refine And.intro ?_ (And.intro (Int.natCast_pos.mpr hq.pos) ?_)
  . rw [hmul, Int.mul_ediv_cancel _ hp_ne]
  . ext
    . simp only [gauss_mul_re]; push_cast; ring
    . simp only [gauss_mul_im]; ring

/-- **`V4-N03` (Positive `p * q^2` Against Negative Prime `-p` Forces Imaginary `S = +-i*q`, e.g. `+20`):** -/
theorem pos_p_sq_against_neg_prime_forces_imag_S (p q : Nat) :
    (GaussInt.mk 0 (q : Int)) ^ 2 * GaussInt.mk (-(p : Int)) 0 =
      GaussInt.mk ((p * (q * q) : Nat) : Int) 0 /\
    (GaussInt.mk 0 (-(q : Int))) ^ 2 * GaussInt.mk (-(p : Int)) 0 =
      GaussInt.mk ((p * (q * q) : Nat) : Int) 0 := by
  constructor <;> (rw [pow_two]; ext <;> (simp only [gauss_mul_re, gauss_mul_im]; push_cast; ring))

/-- **`V4-L01` (LPF Cofactor Inverse-Turn Rotor Law):**
    Stripping `q = n.minFac` from any `n >= 2` multiplies the quarter-turn rotor by `-gaussI`. -/
theorem ownerCofactor_rotor_inverse_turn {n : Nat} (hn : 2 <= n) :
    omegaQuarterTurnRotor (bigOmega5UP (n / n.minFac)) =
      (-gaussI) * omegaQuarterTurnRotor (bigOmega5UP n) := by
  have hq_pr : Nat.Prime n.minFac := Nat.minFac_prime (by linarith)
  have hq_dvd : Dvd.dvd n.minFac n := Nat.minFac_dvd n
  have hmul : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' hq_dvd
  have hq_pos : 1 <= n.minFac := hq_pr.pos
  have ht_pos : 1 <= n / n.minFac := by
    by_contra h0
    have hz : n / n.minFac = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, mul_zero] at hmul; linarith
  have hbo_q : bigOmega5UP n.minFac = 1 := bigOmega5UP_prime_eq_one hq_pr
  have hbo_n : bigOmega5UP n = 1 + bigOmega5UP (n / n.minFac) := by
    calc
      bigOmega5UP n = bigOmega5UP (n.minFac * (n / n.minFac)) := by rw [hmul]
      _ = bigOmega5UP n.minFac + bigOmega5UP (n / n.minFac) := bigOmega5UP_mul hq_pos ht_pos
      _ = 1 + bigOmega5UP (n / n.minFac) := by rw [hbo_q]
  rw [hbo_n, omegaQuarterTurnRotor_add]
  have h1 : omegaQuarterTurnRotor 1 = gaussI := by unfold omegaQuarterTurnRotor; exact pow_one gaussI
  rw [h1, <- mul_assoc]
  have hinv : (-gaussI) * gaussI = 1 := by
    calc
      (-gaussI) * gaussI = -(gaussI * gaussI) := by ring
      _ = -(-1 : GaussInt) := by rw [gaussI_sq]
      _ = 1 := by ring
  rw [hinv, one_mul]

/-- **`V4-P01` + Concrete Acceptance Fixtures (`-15, -20, +20, -49, 32, 96, 315, 1859`):**
    Pairs `#139`'s forced pure-imaginary `GaussCanonicalRSC` root theorem with exact v4.0 rotor checks. -/
theorem gaussCanonicalRSC_neg_ps_sq_and_v4_fixtures :
    (forall (g : GaussCanonicalRSC) (T : Nat), 1 <= T -> g.rSpine = 1 -> g.cPhase = 1 ->
      (evalGaussRSC g = GaussInt.mk (-((T * T : Nat) : Int)) 0 <->
        g.sAmp.re = 0 /\ g.sAmp.im * g.sAmp.im = ((T * T : Nat) : Int))) /\
    triadicIndexedRotor 2 0 0 = GaussInt.mk (-1) 0 /\
    triadicIndexedRotor 1 1 0 = GaussInt.mk 0 (-1) /\
    triadicIndexedRotor 0 1 1 = GaussInt.mk 0 1 /\
    triadicIndexedRotor 1 1 1 = GaussInt.mk (-1) 0 /\
    (-gaussI) * omegaQuarterTurnRotor 4 = omegaQuarterTurnRotor 3 /\
    (-gaussI) * omegaQuarterTurnRotor 3 = omegaQuarterTurnRotor 2 /\
    evalGaussRSC (mkNegPseudoPrimeRSC 7 true) = GaussInt.mk (-49) 0 := by
  refine And.intro (fun g T hT hR hC => neg_pseudosquare_forces_pure_imag_sAmp g T hT hR hC)
    (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))
  . unfold triadicIndexedRotor; ext <;> simp [gaussI, pow_two]
  . unfold triadicIndexedRotor; ext <;> simp [gaussI]
  . unfold triadicIndexedRotor; ext <;> simp [gaussI]
  . unfold triadicIndexedRotor; ext <;> simp [gaussI]
  . unfold omegaQuarterTurnRotor; ext <;> simp [gaussI, pow_succ]
  . unfold omegaQuarterTurnRotor; ext <;> simp [gaussI, pow_succ]
  . unfold evalGaussRSC mkNegPseudoPrimeRSC; ext <;> simp

end

#print axioms bigOmega5UP_mul
#print axioms omegaQuarterTurnRotor_add
#print axioms omegaQuarterTurnRotor_mul_mag
#print axioms omegaQuarterTurnRotor_eq_triadicIndexedRotor
#print axioms omegaQuarterTurnRotor_normSq_eq_one
#print axioms omegaQuarterTurnRotor_period_four
#print axioms omegaQuarterTurnRotor_sq_eq_liouville_and_mod4
#print axioms neg_grid_homogeneous_iff_odd_bigOmega
#print axioms neg_semiprime_quotient_exits_neg_grid
#print axioms pos_p_sq_against_neg_prime_forces_imag_S
#print axioms ownerCofactor_rotor_inverse_turn
#print axioms gaussCanonicalRSC_neg_ps_sq_and_v4_fixtures

end ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor
