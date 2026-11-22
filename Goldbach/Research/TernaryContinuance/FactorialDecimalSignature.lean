import Goldbach.Research.TernaryContinuance.EulerCarrier
import Goldbach.Research.TernaryContinuance.FactorialPlacement
import Goldbach.Research.TernaryContinuance.PrimePowerDigit
import Topologies.ModularSignatures

/-! Executable entry point for the factorial-decimal signature. The
statements for FD-1 through FD-11 are in this file and its factorial imports. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.TernaryContinuance

open Topologies.ModularSignatures (FullModularSignature)
open FlickerWaveform.PrimeFlicker_Definitions
  (clockPhaseNat clockPeriod wavesetDepthPulse wavesetDepthPulse_eq_dvd_indicator)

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

theorem state_signature (u k : ℕ) {v : ℕ} (hv : 0 < v) :
    let s := buildFactorialDecimalState u v k
    (s.partialNum, s.rem) = FullModularSignature (k.factorial * u) v :=
  Prod.ext (partialNum_eq u k hv) (factRem_eq u v k)

/-- Bounded running scan. At each stage only the current remainder is needed. -/
def kempnerScan (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, m, _ => m
  | fuel + 1, m, s => if m * s % v = 0 then m else kempnerScan v fuel (m + 1) (m * s % v)

def kempnerDepthExec (v : ℕ) : ℕ := if v ≤ 1 then 1 else kempnerScan v v 1 (1 % v)

theorem kempnerDepthExec_eq_depth (v : ℕ) : kempnerDepthExec v = depth v := by
  by_cases hv : 2 ≤ v
  · have spec := depth_spec hv
    have scan (fuel m : ℕ) (hm : 1 ≤ m) (hs : m ≤ depth v) (hf : depth v < m + fuel) :
        kempnerScan v fuel m (factRem 1 v (m - 1)) = depth v := by
      induction fuel generalizing m with
      | zero => lia
      | succ f ih =>
        have step : m * factRem 1 v (m - 1) % v = factRem 1 v m := by
          obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by lia : m ≠ 0)
          rfl
        rw [kempnerScan, step]
        by_cases he : m = depth v
        · subst m
          rw [ite_eq_left ((remainder_zero_iff (Nat.coprime_one_left v)).mpr spec.2.2.1)]
        · rw [ite_eq_right (fun h => he (le_antisymm hs ((spec.2.2.2 m hm).mpr
            ((remainder_zero_iff (Nat.coprime_one_left v)).mp h))))]
          exact ih (m + 1) (by lia) (by lia) (by lia)
    rw [kempnerDepthExec, ite_eq_right (by lia : ¬v ≤ 1)]
    exact scan v 1 le_rfl (by lia [spec.1]) (by lia [spec.2.1])
  · simp [kempnerDepthExec, depth, hv, show v ≤ 1 by lia]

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
    lia [Nat.div_add_mod (a + b + carry) k]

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
  rw [show 2 * M = (M - r) + (M + r) by lia]
  exact full_witness hp hq (by lia)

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
    rw [reciprocal_digit (by lia : 0 < a) hlt] at hdigit
    refine ⟨?_, (prime_iff_terminal_digit (by lia)).mpr hdigit⟩
    by_contra hc
    have pf := Nat.minFac_prime (by lia : a ≠ 1)
    have lt : a.minFac < a := lt_of_le_of_ne (Nat.minFac_le (by lia))
      (fun h => hc (h ▸ pf))
    have hd := Nat.dvd_gcd (Nat.dvd_factorial pf.pos (by lia : a.minFac ≤ a - 1))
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
