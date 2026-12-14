import Goldbach.Research.TernaryContinuance.EulerCarrier
import Goldbach.Research.TernaryContinuance.FactorialPlacement
import Goldbach.Research.TernaryContinuance.PrimePowerDigit
import Topologies.ModularSignatures
import Topologies.EuclideanFractionSignatures

/-! Executable entry point for the factorial-decimal signature.
FD-1, FD-2, FD-3, and Kempner depth are re-exported directly from canonical Stage 1
`Topologies.EuclideanFractionSignatures` (`#150`), while `FD-4` through `FD-11`
and all Goldbach/TernaryContinuance witnesses remain intact below. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.TernaryContinuance

open Topologies.ModularSignatures (FullModularSignature)
open Topologies
open FlickerWaveform.PrimeFlicker_Definitions
  (clockPhaseNat clockPeriod wavesetDepthPulse wavesetDepthPulse_eq_dvd_indicator)

-- ============================================================================
-- Stage 1 (#150) Canonical Re-Exports: FD-1, FD-2, FD-3 & Factorial Bridge
-- ============================================================================

/-- Lifts a `ℕ` rational pair `(u, v)` (`0 < v`) into `#150`'s canonical `FractionPair`. -/
def natFractionPair (u : ℕ) {v : ℕ} (hv : 0 < v) : EuclideanFractionSignatures.FractionPair :=
  { u := (u : ℤ), v := v, hv := hv }

/-- Re-exported `#150` factorial mixed-radix place evaluator for `(u, v)` at depth `k`. -/
def efsFactorialPlace (u : ℕ) {v : ℕ} (hv : 0 < v) (k : ℕ) :
    EuclideanFractionSignatures.MixedRadixPlace :=
  EuclideanFractionSignatures.mixedRadixPlaceExec
    EuclideanFractionSignatures.factorialAnchor (natFractionPair u hv) k

/-- Exact agreement between `#150` `factorialAnchor` remainder and local `factRem`. -/
theorem efsFactorialPlace_rem_eq_factRem (u k : ℕ) {v : ℕ} (hv : 0 < v) :
    (efsFactorialPlace u hv k).rem = factRem u v k := by
  have h1 := (EuclideanFractionSignatures.ef28_factorial_fd_specialization (natFractionPair u hv) k).1
  have hMod :
      (((k.factorial : ℤ) * (u : ℤ)) % (v : ℤ)) = (((k.factorial * u) % v : ℕ) : ℤ) := by
    rw [← Int.natCast_mul, ← Int.natCast_emod]
  have hZ : ((efsFactorialPlace u hv k).rem : ℤ) = (((k.factorial * u) % v : ℕ) : ℤ) :=
    h1.trans hMod
  rw [factRem_eq u v k]
  exact Int.ofNat.inj hZ

/-- Exact agreement between `#150` `factorialAnchor` partial numerator and local `partialNum`. -/
theorem efsFactorialPlace_partialNum_eq_partialNum (u k : ℕ) {v : ℕ} (hv : 0 < v) :
    (efsFactorialPlace u hv k).partialNum = (partialNum u v k : ℤ) := by
  have h2 : (k.factorial : ℤ) * (u : ℤ) =
      (efsFactorialPlace u hv k).partialNum * (v : ℤ) + ((efsFactorialPlace u hv k).rem : ℤ) :=
    (EuclideanFractionSignatures.ef28_factorial_fd_specialization (natFractionPair u hv) k).2.1
  have hRem := efsFactorialPlace_rem_eq_factRem u k hv
  rw [hRem, factRem_eq u v k] at h2
  have hNat : ((k.factorial * u) / v) * v + (k.factorial * u) % v = k.factorial * u := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod (k.factorial * u) v
  have hZNat :
      (((k.factorial * u) / v : ℕ) : ℤ) * (v : ℤ) + (((k.factorial * u) % v : ℕ) : ℤ) =
        (k.factorial : ℤ) * (u : ℤ) := by
    rw [← Int.natCast_mul, ← Int.natCast_add, hNat, Int.natCast_mul]
  have hEqSum :
      (efsFactorialPlace u hv k).partialNum * (v : ℤ) + (((k.factorial * u) % v : ℕ) : ℤ) =
        (((k.factorial * u) / v : ℕ) : ℤ) * (v : ℤ) + (((k.factorial * u) % v : ℕ) : ℤ) :=
    h2.symm.trans hZNat.symm
  have hEqMul :
      (efsFactorialPlace u hv k).partialNum * (v : ℤ) =
        (((k.factorial * u) / v : ℕ) : ℤ) * (v : ℤ) :=
    add_right_cancel hEqSum
  have hvNe : (v : ℤ) ≠ 0 := Int.ne_of_gt (Int.natCast_pos.mpr hv)
  have hQ : (efsFactorialPlace u hv k).partialNum = (((k.factorial * u) / v : ℕ) : ℤ) :=
    Int.eq_of_mul_eq_mul_right hvNe hEqMul
  rw [partialNum_eq u k hv]
  exact hQ

/-- `FD-1` re-exported directly from `#150` (`ef11` / `ef28.1`). -/
theorem fd1_rem_from_efs (u k : ℕ) {v : ℕ} (hv : 0 < v) :
    ((efsFactorialPlace u hv k).rem : ℤ) = (((k.factorial : ℤ) * (u : ℤ)) % (v : ℤ)) ∧
    (efsFactorialPlace u hv k).rem = factRem u v k :=
  ⟨(EuclideanFractionSignatures.ef28_factorial_fd_specialization (natFractionPair u hv) k).1,
   efsFactorialPlace_rem_eq_factRem u k hv⟩

/-- `FD-2` re-exported directly from `#150` (`ef12` / `ef28.2.1`) in both `ℤ` and `ℕ`. -/
theorem fd2_identity_from_efs (u k : ℕ) {v : ℕ} (hv : 0 < v) :
    (k.factorial : ℤ) * (u : ℤ) =
      (efsFactorialPlace u hv k).partialNum * (v : ℤ) + ((efsFactorialPlace u hv k).rem : ℤ) ∧
    k.factorial * u = partialNum u v k * v + factRem u v k := by
  have h2 : (k.factorial : ℤ) * (u : ℤ) =
      (efsFactorialPlace u hv k).partialNum * (v : ℤ) + ((efsFactorialPlace u hv k).rem : ℤ) :=
    (EuclideanFractionSignatures.ef28_factorial_fd_specialization (natFractionPair u hv) k).2.1
  refine ⟨h2, ?_⟩
  have hP := efsFactorialPlace_partialNum_eq_partialNum u k hv
  have hR := efsFactorialPlace_rem_eq_factRem u k hv
  rw [hP, hR] at h2
  have hZ : ((k.factorial * u : ℕ) : ℤ) = ((partialNum u v k * v + factRem u v k : ℕ) : ℤ) := by
    rw [Int.natCast_mul, Int.natCast_add, Int.natCast_mul]
    exact h2
  exact Int.ofNat.inj hZ

/-- `FD-3` re-exported directly from `#150` (`ef13` / `ef28.2.2`), bridged to `FullModularSignature`. -/
theorem fd3_signedQR_from_efs (u k : ℕ) {v : ℕ} (hv : 0 < v) :
    let P := efsFactorialPlace u hv k
    let S := EuclideanFractionSignatures.signedQRPairExec ((k.factorial : ℤ) * (u : ℤ)) v
    (P.partialNum = S.quot ∧ P.rem = S.rem) ∧
    (P.partialNum.toNat, P.rem) = FullModularSignature (k.factorial * u) v := by
  have h3 := (EuclideanFractionSignatures.ef28_factorial_fd_specialization (natFractionPair u hv) k).2.2
  have hP := efsFactorialPlace_partialNum_eq_partialNum u k hv
  have hR := efsFactorialPlace_rem_eq_factRem u k hv
  refine ⟨h3, ?_⟩
  rw [hP, Int.toNat_natCast, hR]
  exact Prod.ext (partialNum_eq u k hv) (factRem_eq u v k)

-- ============================================================================
-- Preserved Public State Carrier & Signature Bridge
-- ============================================================================

structure FactorialDecimalState where
  num : ℕ
  den : ℕ
  depth : ℕ
  intPart : ℕ
  partialNum : ℕ
  rem : ℕ
  deriving DecidableEq, Repr

def buildFactorialDecimalState (u v k : ℕ) : FactorialDecimalState :=
  ⟨u, v, k, u / v, partialNum u v k, factRem u v k⟩

/-- Exact state correspondence between `buildFactorialDecimalState` and `#150` `efsFactorialPlace`. -/
theorem buildFactorialDecimalState_eq_efs (u k : ℕ) {v : ℕ} (hv : 0 < v) :
    let s := buildFactorialDecimalState u v k
    let P := efsFactorialPlace u hv k
    s.partialNum = P.partialNum.toNat ∧ s.rem = P.rem := by
  dsimp only [buildFactorialDecimalState]
  rw [efsFactorialPlace_partialNum_eq_partialNum u k hv, Int.toNat_natCast,
    efsFactorialPlace_rem_eq_factRem u k hv]
  exact ⟨rfl, rfl⟩

/-- Preserved public `FD-3` entry point, now routed directly through `#150`. -/
theorem state_signature (u k : ℕ) {v : ℕ} (hv : 0 < v) :
    let s := buildFactorialDecimalState u v k
    (s.partialNum, s.rem) = FullModularSignature (k.factorial * u) v := by
  have ⟨hP, hR⟩ := buildFactorialDecimalState_eq_efs u k hv
  have hBridge := (fd3_signedQR_from_efs u k hv).2
  dsimp only at hP hR ⊢
  rw [hP, hR]
  exact hBridge

-- ============================================================================
-- Kempner Depth Re-Exported Directly From `#150` (`ef02`, `ef07`, `ef18`, `ef19`)
-- ============================================================================

/-- Preserved running modular scan kept for backward compatibility with downstream callers. -/
def kempnerScan (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, m, _ => m
  | fuel + 1, m, s => if m * s % v = 0 then m else kempnerScan v fuel (m + 1) (m * s % v)

/-- Kempner depth re-exported directly from `#150` (`EuclideanFractionSignatures.kempnerDepthExec`),
    preserving the TernaryContinuance floor `v ≤ 1 ↦ 1`. -/
def kempnerDepthExec (v : ℕ) : ℕ :=
  if v ≤ 1 then 1 else EuclideanFractionSignatures.kempnerDepthExec v

/-- Direct definitional identity with `#150` for all `2 ≤ v`. -/
theorem kempnerDepthExec_eq_efs {v : ℕ} (hv : 2 ≤ v) :
    kempnerDepthExec v = EuclideanFractionSignatures.kempnerDepthExec v := by
  have hnotLe1 : ¬ (v ≤ 1) := Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hv)
  rw [kempnerDepthExec, ite_eq_right hnotLe1]

private theorem efs_unit_cDen_eq {v : ℕ} (hv : 0 < v) :
    (EuclideanFractionSignatures.terminalConvergent
      (EuclideanFractionSignatures.euclideanFractionSigExec (natFractionPair 1 hv))).cDen = v := by
  have hgcd : (EuclideanFractionSignatures.euclideanFractionSigExec (natFractionPair 1 hv)).scaleGcd = 1 := by
    rw [EuclideanFractionSignatures.ef02_euclidean_scaleGcd_eq_gcd]
    unfold Int.gcd
    exact Nat.gcd_one_left v
  have hvEq := (EuclideanFractionSignatures.ef07_convergent_terminal_scale_preservation (natFractionPair 1 hv)).2
  change (EuclideanFractionSignatures.euclideanFractionSigExec (natFractionPair 1 hv)).scaleGcd *
    (EuclideanFractionSignatures.terminalConvergent
      (EuclideanFractionSignatures.euclideanFractionSigExec (natFractionPair 1 hv))).cDen = v at hvEq
  rw [hgcd, Nat.one_mul] at hvEq
  exact hvEq

/-- Preserved public Kempner theorem, now proved directly from `#150` (`ef18`, `ef19`). -/
theorem kempnerDepthExec_eq_depth (v : ℕ) : kempnerDepthExec v = depth v := by
  by_cases hv : 2 ≤ v
  · have hvPos : 0 < v := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hv
    have hnotLe1 : ¬ (v ≤ 1) := Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hv)
    have hspec := depth_spec hv
    have hcDen := efs_unit_cDen_eq hvPos
    have h19 := EuclideanFractionSignatures.ef19_factorial_always_terminates_at_kempner (natFractionPair 1 hvPos)
    dsimp only at h19
    rw [hcDen] at h19
    rcases h19 with ⟨hremZero, hremMin, _⟩
    have hK_dvd : v ∣ Nat.factorial (EuclideanFractionSignatures.kempnerDepthExec v) := by
      rw [EuclideanFractionSignatures.ef18_anchor_terminates_iff_dvd, hcDen,
        EuclideanFractionSignatures.factorialAnchor_prod] at hremZero
      exact hremZero
    have hK_pos : 1 ≤ EuclideanFractionSignatures.kempnerDepthExec v := by
      rcases Nat.eq_zero_or_pos (EuclideanFractionSignatures.kempnerDepthExec v) with h0 | hpos
      · exfalso
        rw [h0, Nat.factorial_zero] at hK_dvd
        exact hnotLe1 (Nat.le_of_dvd Nat.zero_lt_one hK_dvd)
      · exact hpos
    have hDepthLeK : depth v ≤ EuclideanFractionSignatures.kempnerDepthExec v :=
      (hspec.2.2.2 (EuclideanFractionSignatures.kempnerDepthExec v) hK_pos).mpr hK_dvd
    have hKLeDepth : EuclideanFractionSignatures.kempnerDepthExec v ≤ depth v := by
      rcases le_or_gt (EuclideanFractionSignatures.kempnerDepthExec v) (depth v) with hle | hgt
      · exact hle
      · exfalso
        have hDepthZero :
            (EuclideanFractionSignatures.mixedRadixPlaceExec
              EuclideanFractionSignatures.factorialAnchor (natFractionPair 1 hvPos) (depth v)).rem = 0 := by
          rw [EuclideanFractionSignatures.ef18_anchor_terminates_iff_dvd, hcDen,
            EuclideanFractionSignatures.factorialAnchor_prod]
          exact hspec.2.2.1
        exact hremMin (depth v) hgt hDepthZero
    rw [kempnerDepthExec_eq_efs hv]
    exact Nat.le_antisymm hKLeDepth hDepthLeK
  · have hle1 : v ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hv)
    simp [kempnerDepthExec, depth, hv, hle1]

/-- Re-exported `#150` reciprocal-pair Kempner depth ceiling for `(a + b) / (a * b) = 1/a + 1/b`. -/
theorem reciprocal_pair_kempner_ceiling_from_efs (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    let x : EuclideanFractionSignatures.FractionPair :=
      { u := ((a + b : ℕ) : ℤ), v := a * b, hv := Nat.mul_pos ha hb }
    let cDen := (EuclideanFractionSignatures.terminalConvergent
      (EuclideanFractionSignatures.euclideanFractionSigExec x)).cDen
    EuclideanFractionSignatures.kempnerDepthExec cDen ≤
      max (EuclideanFractionSignatures.kempnerDepthExec a)
        (EuclideanFractionSignatures.kempnerDepthExec b) :=
  EuclideanFractionSignatures.ef22_reciprocal_pair_kempner_ceiling a b ha hb

/-- Least significant place first, carrying toward the integer part. -/
def addDigitsRev (k : ℕ) (pairs : List (ℕ × ℕ)) (carry : ℕ) : List ℕ × ℕ :=
  match pairs with
  | [] => ([], carry)
  | (a, b) :: rest =>
    let total := a + b + carry
    let tail := addDigitsRev (k - 1) rest (total / k)
    (total % k :: tail.1, tail.2)

/-- Value of a reversed list of factorial digits and its integer carry. -/
def readDigitsRev (k : ℕ) (digits : List ℕ) (top : ℕ) : ℕ :=
  match digits with
  | [] => top
  | d :: ds => d + k * readDigitsRev (k - 1) ds top

/-- The complete right-to-left carry preserves the value of both digit lists. -/
theorem addDigitsRev_correct (k carry : ℕ) (pairs : List (ℕ × ℕ)) :
    readDigitsRev k (pairs.map Prod.fst) 0 + readDigitsRev k (pairs.map Prod.snd) 0 + carry =
      readDigitsRev k (addDigitsRev k pairs carry).1 (addDigitsRev k pairs carry).2 := by
  induction pairs generalizing k carry with
  | nil => simp [addDigitsRev, readDigitsRev]
  | cons x xs ih =>
    obtain ⟨a, b⟩ := x
    simp only [List.map_cons, addDigitsRev, readDigitsRev]
    rw [← ih, Nat.mul_add, Nat.mul_add]
    linarith only [Nat.div_add_mod (a + b + carry) k]

/-- The terminal factorial digit is literally the receiver's canonical
Pven/Flicker clock coordinate on anchor D. -/
theorem final_digit_eq_clock {u p D : ℕ} (hp : p.Prime) (hD : 1 ≤ D) (ht : depth D < p)
    (hc : u.Coprime (p * D)) :
    factDigit u (p * D) p = clockPhaseNat D p (u : ℤ) := by
  obtain ⟨_, _, hlt, hm⟩ := gpf_final_phase hp hD ht hc
  have hit := Nat.dvd_of_mod_eq_zero hm
  have hup := hp.coprime_iff_not_dvd.mp ((hc.coprime_dvd_right (dvd_mul_right p D)).symm)
  have cop := (hp.coprime_iff_not_dvd.mpr (fun h => hup
    ((Nat.dvd_add_right (Nat.dvd_mul_right_of_dvd h _)).mp hit))).symm
  have pulse := wavesetDepthPulse_eq_dvd_indicator (A := D) (e := 1)
    (t := factDigit u (p * D) p) (r := u) hp.pos
  rw [pow_one, ite_eq_left hit] at pulse
  by_contra h
  simp [wavesetDepthPulse, clockPeriod, cop.gcd_eq_one, Nat.mod_eq_of_lt hlt, h] at pulse

/-- The target and procession radius in FD-11, with strict off-diagonal guards. -/
theorem radius_witness {M r : ℕ} (hr : 0 < r) (hrM : r < M)
    (hp : (M - r).Prime) (hq : (M + r).Prime) :
    let p := M - r
    let q := M + r
    (2 * M).Coprime (p * q) ∧ depth (p * q) = q ∧ peel (p * q) (p - 1) = 1 ∧
      peel (p * q) p = p ∧ factRem (2 * M) (p * q) q = 0 ∧
      factDigit (2 * M) (p * q) q = q - 1 ∧
      ∀ k, p < k → k ≤ q → factDigit (2 * M) (p * q) k = factDigit 1 q k := by
  dsimp only
  have hsub : M - r + r = M := Nat.sub_add_cancel (Nat.le_of_lt hrM)
  rw [show 2 * M = (M - r) + (M + r) by linarith only [hsub]]
  exact full_witness hp hq (by linarith only [hsub, hr])

/-- Two of the FD-11 readings suffice to recognize both endpoints of any
off-diagonal row. A composite lower endpoint already contributes a proper
divisor to the peel before its own place. -/
theorem pair_iff_factorial_readings {a b : ℕ} (ha : 2 ≤ a) (hlt : a < b) :
    a.Prime ∧ b.Prime ↔
      peel (a * b) (a - 1) = 1 ∧ factDigit (a + b) (a * b) b = b - 1 := by
  constructor
  · rintro ⟨pa, pb⟩
    obtain ⟨_, _, hpeel, _, _, hdigit, _⟩ := full_witness pa pb hlt
    exact ⟨hpeel, hdigit⟩
  · rintro ⟨hpeel, hdigit⟩
    have ha0 : 0 < a := Nat.lt_of_lt_of_le Nat.zero_lt_two ha
    rw [reciprocal_digit ha0 hlt] at hdigit
    refine ⟨?_, (prime_iff_terminal_digit (Nat.le_trans ha (Nat.le_of_lt hlt))).mpr hdigit⟩
    by_contra hc
    have pf := Nat.minFac_prime (by linarith only [ha] : a ≠ 1)
    have lt : a.minFac < a := lt_of_le_of_ne (Nat.minFac_le ha0)
      (fun h => hc (h ▸ pf))
    have hd := Nat.dvd_gcd (Nat.dvd_factorial pf.pos (Nat.le_sub_one_of_lt lt))
      ((Nat.minFac_dvd a).trans (dvd_mul_right a b))
    rw [← peel_eq, hpeel, Nat.dvd_one] at hd
    exact pf.ne_one hd

/-- The terminal digit of 20/99 accepts the upper prime 11. Its lower
endpoint 9 is caught by the earlier peel. -/
theorem composite_lower_check : factDigit 20 99 11 = 10 ∧ peel 99 8 = 9 := ⟨rfl, rfl⟩

private theorem terminal_cp_4 : (kempnerDepthExec 4, factDigit 1 4 4) = (4, 2) := rfl
private theorem terminal_cp_7 : (kempnerDepthExec 7, factDigit 1 7 7) = (7, 6) := rfl
private theorem terminal_cp_49 : (kempnerDepthExec 49, factDigit 1 49 14) = (14, 2) := rfl
private theorem terminal_cp_343 : (kempnerDepthExec 343, factDigit 1 343 21) = (21, 15) := rfl
private theorem terminal_cp_1001 : (kempnerDepthExec 1001, factDigit 1 1001 13) = (13, 1) := rfl

/-- All terminal-depth and digit examples in the closing specification.
The shell boundary and the E=100 witness are in factorial_checkpoints. -/
theorem terminal_checkpoints :
    (kempnerDepthExec 4, factDigit 1 4 4) = (4, 2) ∧
    (kempnerDepthExec 7, factDigit 1 7 7) = (7, 6) ∧
    (kempnerDepthExec 49, factDigit 1 49 14) = (14, 2) ∧
    (kempnerDepthExec 343, factDigit 1 343 21) = (21, 15) ∧
    (kempnerDepthExec 1001, factDigit 1 1001 13) = (13, 1) :=
  ⟨terminal_cp_4, terminal_cp_7, terminal_cp_49, terminal_cp_343, terminal_cp_1001⟩

end ExactFlickerTheorem.Goldbach.Research.TernaryContinuance
