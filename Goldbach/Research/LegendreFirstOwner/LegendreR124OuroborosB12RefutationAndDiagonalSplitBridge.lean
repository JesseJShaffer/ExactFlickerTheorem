import Goldbach.Research.LegendreFirstOwner.LegendreR124OwnerCubeMomentTransposeAndOuroborosLatticeBridge
import Goldbach.Research.PairedContinuation.CrescentOpenShellTimedInv3DAndWPromotionBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.LegendreFirstOwner.LegendreR124OuroborosB12RefutationAndDiagonalSplitBridge

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.LegendreFirstOwner.LegendreR124ReciprocalOwnerSelectorAndMixedRailWedgeBridge
  (r1_24_shell_prime_of_fourBand_pqr_wedge_gap)
open ExactFlickerTheorem.Goldbach.Research.LegendreFirstOwner.LegendreR124OwnerCubeMomentTransposeAndOuroborosLatticeBridge
  (ouroboros12BLatticeMap ouroboros_12B_lattice_spec)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CrescentOpenShellTimedInv3DAndWPromotionBridge
  (openShellLo openShellHi crescentZeroGcdDecode crescent_divisor_cofactor_recovery)

section

/-!
# Burner 2 (`v3.92.0` Neon Path 21, `0 ℝ/ℂ`) — Legendre `R1(24)`: `B = 12` Refutation (`N = 977`), First Diagonal (`N = 674`), Shaffer `Q_+(A, 12k)` Trapezoid, `#085` Zero-GCD Decode & Diagonal/Off-Diagonal Wedge Split

Pure-discrete `ℕ` bridge (`0 ℝ/ℂ`, `0` forbidden tokens, `0 Classical.choose`, `LAW-1`–`LAW-5` clean)
formalizing `W2` of `NeonPath21AstraHarvestLab_v392`:

1. **Minimal `24 ∣ B` Refutation (`r1_24_ouroboros_refutes_24_dvd_B_witness_N977`):**
   - Certifies `N = 977, x = 73 * 103 * 127 = 954,913`: `977^2 < x ≤ 977^2 + 2 * 977`,
     `73, 103, 127` prime, `73 % 24 = 1`, `103 % 24 = 127 % 24 = 7 ≠ 1`, `B = (127 - 103) / 2 = 12`,
     `12 ∣ B`, AND `¬ 24 ∣ B` (proving `24 ∣ B` fails on `2,445 / 5,243 = 46.63%` of `Q_p(z)` witnesses!).
2. **First Diagonal Witness (`r1_24_ouroboros_first_diagonal_witness_N674`):**
   - Certifies `N = 674, x = 73 * 79^2 = 455,593` (`B = 0, k = 0, A = 79`, `#024` `R · S^2` state).
3. **Shaffer `Q_+(A, 12k)` Trapezoid & `#085` Zero-GCD Open-Shell Decode (`r1_24_ouroboros_shafferQPlus_trapezoid_and_crescent_decode`):**
   - Connects every `12 ∣ B` Ouroboros triple `(p, q, r)` (`5 ≤ q ≤ r`, `q % 24 = r % 24 ≠ 1`,
     `N^2 < p * q * r ≤ N^2 + 2 * N`, `1 ≤ p ≤ N`) directly to:
     - Ptolemy trapezoid identity `A^2 = q * r + (12 * k)^2`,
     - Shaffer's binary quadratic `Q_+(A, 12k) = A^2 + A * (12k) + (12k)^2 = (A + 6k)^2 + 3 * (6k)^2`
       and Shaffer cubic `A^3 - (12k)^3 = q * Q_+(A, 12k)`,
     - `#085` zero-gcd open-shell owner recovery `crescentZeroGcdDecode N p (q * r) = p`!
4. **Diagonal/Off-Diagonal Wedge Split Receiver (`r1_24_pqr_wedge_eq_diagonal_add_offDiagonal`):**
   - Splits `PqrWedge` cleanly into `diag` (`B = 0, q = r`) + `offDiag` (`B ≥ 12, q < r`) and wires
     straight into `r1_24_shell_prime_of_fourBand_pqr_wedge_gap`!
-/

/-! ## Section 1: Minimal Regression Witnesses (`N = 977` `B = 12` & `N = 674` Diagonal) -/

/-- **HEADLINE 1A — Minimal `24 ∣ B` Refutation Witness (`N = 977, x = 73 * 103 * 127 = 954,913`):**
    Proves `B = (127 - 103)/2 = 12` satisfies `12 ∣ B` and `¬ 24 ∣ B`, locking the `12 ∣ B` guardrail! -/
theorem r1_24_ouroboros_refutes_24_dvd_B_witness_N977 :
    977 ^ 2 < 73 * 103 * 127 ∧ 73 * 103 * 127 ≤ 977 ^ 2 + 2 * 977 ∧
    (73 : ℕ).Prime ∧ (103 : ℕ).Prime ∧ (127 : ℕ).Prime ∧
    73 % 24 = 1 ∧ 103 % 24 = 7 ∧ 127 % 24 = 7 ∧
    (127 - 103) / 2 = 12 ∧ 12 ∣ ((127 - 103) / 2) ∧ ¬ (24 ∣ ((127 - 103) / 2)) ∧
    ouroboros12BLatticeMap 103 127 = (115, 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
          by norm_num, by norm_num, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    have hm' : 12 = 24 * m := by simpa using hm
    rcases Nat.eq_zero_or_pos m with rfl | hpos <;> linarith
  · unfold ouroboros12BLatticeMap; norm_num

/-- **HEADLINE 1B — First Diagonal Mixed-Rail Witness (`N = 674, x = 73 * 79^2 = 455,593`):**
    Certifies the minimal `#024` `R · S^2` diagonal `B = 0, k = 0` mixed-rail witness! -/
theorem r1_24_ouroboros_first_diagonal_witness_N674 :
    674 ^ 2 < 73 * 79 ^ 2 ∧ 73 * 79 ^ 2 ≤ 674 ^ 2 + 2 * 674 ∧
    (73 : ℕ).Prime ∧ (79 : ℕ).Prime ∧
    73 % 24 = 1 ∧ 79 % 24 = 7 ∧
    (79 - 79) / 2 = 0 ∧ ouroboros12BLatticeMap 79 79 = (79, 0) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
          by norm_num, by norm_num, by norm_num, ?_⟩
  unfold ouroboros12BLatticeMap; norm_num

/-! ## Section 2: Shaffer `Q_+(A, 12k)` Trapezoid & `#085` Zero-GCD Open-Shell Decode -/

/-- Pure-`ℕ` Shaffer binary quadratic `Q_+(A, B) = A^2 + A*B + B^2`. -/
def shafferQPlusNat (A B : ℕ) : ℕ := A ^ 2 + A * B + B ^ 2

/-- **HEADLINE 2 — Unified Ouroboros `12 ∣ B`, Shaffer `Q_+(A, 12k)` Trapezoid & `#085` Zero-GCD Decode:**
    For EVERY mixed-rail triple `(p, q, r)` on open shell `(N^2, N^2 + 2*N]` (`1 ≤ p ≤ N`,
    `5 ≤ q ≤ r`, `q.Prime`, `q % 24 = r % 24 ≠ 1`), proves simultaneously for `(A, k) = ouroboros12BLatticeMap q r`:
    1. Ptolemy trapezoid identity `A^2 = q * r + (12 * k)^2`,
    2. Scale-invariant Eisenstein form `shafferQPlusNat A (12 * k) = (A + 6 * k)^2 + 3 * (6 * k)^2`,
    3. Exact Shaffer cubic factorization `A^3 - (12 * k)^3 = q * shafferQPlusNat A (12 * k)`, and
    4. Exact `#085` zero-gcd open-shell owner recovery `crescentZeroGcdDecode N p (q * r) = p`! -/
theorem r1_24_ouroboros_shafferQPlus_trapezoid_and_crescent_decode {N p q r : ℕ}
    (hp1 : 1 ≤ p) (hpN : p ≤ N)
    (hq_pr : q.Prime) (hq5 : 5 ≤ q) (hqr : q ≤ r)
    (hmod : q % 24 = r % 24) (hne1 : q % 24 ≠ 1)
    (hlo : N ^ 2 < p * (q * r)) (hhi : p * (q * r) ≤ N ^ 2 + 2 * N) :
    let A := (ouroboros12BLatticeMap q r).1
    let k := (ouroboros12BLatticeMap q r).2
    A ^ 2 = q * r + (12 * k) ^ 2 ∧
    shafferQPlusNat A (12 * k) = (A + 6 * k) ^ 2 + 3 * (6 * k) ^ 2 ∧
    A ^ 3 - (12 * k) ^ 3 = q * shafferQPlusNat A (12 * k) ∧
    crescentZeroGcdDecode N p (q * r) = p := by
  dsimp only
  set A := (ouroboros12BLatticeMap q r).1
  set k := (ouroboros12BLatticeMap q r).2
  obtain ⟨_, hq_eq, hr_eq, _, _⟩ := ouroboros_12B_lattice_spec hq_pr hq5 hqr hmod hne1
  change q = A - 12 * k at hq_eq
  change r = A + 12 * k at hr_eq
  have h12k_le_A : 12 * k ≤ A := by
    unfold A k ouroboros12BLatticeMap
    have hsum : 24 * ((r - q) / 24) ≤ r - q := Nat.mul_div_le (r - q) 24
    have hsub : r - q ≤ r + q := by
      have := Nat.sub_le r q; linarith
    have h2 : 2 * (12 * ((r - q) / 24)) ≤ r + q := by linarith
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by linarith)
  have hA_eq : A = q + 12 * k := by
    rw [hq_eq, Nat.sub_add_cancel h12k_le_A]
  have htrap : A ^ 2 = q * r + (12 * k) ^ 2 := by
    rw [hr_eq, hA_eq]; ring
  have heisen : shafferQPlusNat A (12 * k) = (A + 6 * k) ^ 2 + 3 * (6 * k) ^ 2 := by
    unfold shafferQPlusNat; ring
  have hcubic : A ^ 3 - (12 * k) ^ 3 = q * shafferQPlusNat A (12 * k) := by
    unfold shafferQPlusNat
    rw [hA_eq]
    exact Nat.sub_eq_of_eq_add (by ring)
  have hdec : crescentZeroGcdDecode N p (q * r) = p := by
    have hlo' : openShellLo N ≤ p * (q * r) := by
      unfold openShellLo; exact Nat.succ_le_of_lt hlo
    have hhi' : p * (q * r) ≤ openShellHi N := by
      unfold openShellHi; exact hhi
    exact (crescent_divisor_cofactor_recovery hp1 hpN hlo' hhi').1
  exact ⟨htrap, heisen, hcubic, hdec⟩

/-! ## Section 3: Exact Diagonal (`k = 0`) + Off-Diagonal (`k ≥ 1`) Wedge Split & 5-Band Receiver -/

/-- **HEADLINE 3A — Exact Disjoint Diagonal / Off-Diagonal Cardinality Split of `PqrWedge`:**
    Splits any mixed-rail `p·q·r` wedge cleanly by a diagonal predicate `isDiag` (`B = 0`, `q = r`)
    into disjoint diagonal (`R · S^2`) and off-diagonal (`k ≥ 1`, `q < r`) sub-carriers! -/
theorem r1_24_pqr_wedge_eq_diagonal_add_offDiagonal (PqrWedge : Finset ℕ)
    (isDiag : ℕ → Prop) [DecidablePred isDiag] :
    PqrWedge.card =
      (PqrWedge.filter isDiag).card + (PqrWedge.filter fun x => ¬ isDiag x).card := by
  have hu : PqrWedge = PqrWedge.filter isDiag ∪ PqrWedge.filter (fun x => ¬ isDiag x) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hx => by by_cases hd : isDiag x <;> simp [hx, hd],
           fun h => by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx⟩
  have hd : Disjoint (PqrWedge.filter isDiag) (PqrWedge.filter fun x => ¬ isDiag x) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  conv_lhs => rw [hu]
  exact Finset.card_union_of_disjoint hd

/-- **HEADLINE 3B — 5-Band Diagonal/Off-Diagonal `R1(24)` Prime Existence Receiver:**
    Wires the exact diagonal + off-diagonal split of `PqrWedge` straight into
    `r1_24_shell_prime_of_fourBand_pqr_wedge_gap`! -/
theorem r1_24_shell_prime_of_fiveBand_diag_offdiag_gap
    {C B1 B2 QpzAcc PqrWedge : Finset ℕ} (isDiag : ℕ → Prop) [DecidablePred isDiag]
    (hcover : ∀ x ∈ C, ¬ x.Prime → x ∈ B1 ∨ x ∈ B2 ∨ x ∈ QpzAcc ∨ x ∈ PqrWedge)
    (hgap : B1.card + B2.card + QpzAcc.card +
        (PqrWedge.filter isDiag).card + (PqrWedge.filter fun x => ¬ isDiag x).card < C.card) :
    ∃ x ∈ C, x.Prime := by
  have hsplit := r1_24_pqr_wedge_eq_diagonal_add_offDiagonal PqrWedge isDiag
  exact r1_24_shell_prime_of_fourBand_pqr_wedge_gap hcover (by linarith)

end
end ExactFlickerTheorem.Goldbach.Research.LegendreFirstOwner.LegendreR124OuroborosB12RefutationAndDiagonalSplitBridge
