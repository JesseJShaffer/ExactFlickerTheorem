module

public import Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
public import Goldbach.Research.PairedContinuation.OperationalWaveSumCommRingAndWalkBridge
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Korial105120121Class3HybridAndShadowBombBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
  (b_pulse_z b_pulse_z_eq_one_iff_dvd b_pulse_z_eq_zero_iff_not_dvd iterFwdDiff korial
   korial_eq_factorial_mul_choose factorial_dvd_korial)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OperationalWaveSumCommRingAndWalkBridge
  (sHat four_mul_eq_sHat_sub)

/-!
# K-orial `105 / 120 / 121` Class-3 Hybrid, Parity/Isolation Switches & `Δ³` Shadow Bomb

Pure discrete `ℕ`/`ℤ` (`LAW-4` & `LAW-5` clean: zero real/complex imports, deterministic):
1. Constructive `105 / 120 / 121` Class-3 Hybrid decomposition of the gap `113..127` (`R12-POS-GB1`)
   certified via `#016` `b_pulse_z`;
2. Half-factorial K-orial identities (`K(4, 4) = 840 = 7!/3!`, `K(20, 3) = 9240 = 4 * 2310`),
   length-3 mod-12 parity switches (`K(17, 3) % 12 = 6` vs. `K(11, 3) % 12 = 0`), and the general
   & `K(4, 4) = 840, q = 11` channel-isolation switch (`-11` vs. `110`);
3. Exact discrete `Δ³` Newton Shadow Bomb annihilation (`iterFwdDiff 3 = 0`), `sHat` coupling,
   and squared-gear congruence & Run 12B orbit witnesses (`R12-POS-CAY1`).
-/

-- ============================================================================
-- Section 1: Constructive `105 / 120 / 121` Class-3 Hybrid Gap `113..127`
-- ============================================================================

def class1Core120 : Finset ℕ := {114, 115, 116, 117, 118, 120, 122, 123, 124, 125, 126}
def primorialBridge105 : Finset ℕ := {119}
def squareOnset121 : Finset ℕ := {121}

private lemma mem_Icc_114_126_cases {x : ℕ} (hx : x ∈ Finset.Icc 114 126) :
    x = 114 ∨ x = 115 ∨ x = 116 ∨ x = 117 ∨ x = 118 ∨ x = 119 ∨ x = 120 ∨
    x = 121 ∨ x = 122 ∨ x = 123 ∨ x = 124 ∨ x = 125 ∨ x = 126 := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hx
  have hsub_le : x - 114 ≤ 12 := Nat.sub_le_of_le_add (by linarith)
  have hx_eq : x = 114 + (x - 114) := (Nat.add_sub_cancel' hlo).symm
  match hd : x - 114 with
  | 0 => exact Or.inl (by linarith)
  | 1 => exact Or.inr (Or.inl (by linarith))
  | 2 => exact Or.inr (Or.inr (Or.inl (by linarith)))
  | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
  | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))
  | 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))
  | 6 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))
  | 7 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))))
  | 8 =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))))
  | 9 =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))))))
  | 10 =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))))))
  | 11 =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))))))))
  | 12 =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))))))))))
  | _ + 13 =>
      rw [hd] at hsub_le
      exact False.elim (by linarith)

private lemma class3_hybrid_disjoint :
    Disjoint class1Core120 primorialBridge105 ∧
    Disjoint class1Core120 squareOnset121 ∧
    Disjoint primorialBridge105 squareOnset121 := by
  refine ⟨Finset.disjoint_left.mpr fun x hx hy => ?_,
    Finset.disjoint_left.mpr fun x hx hy => ?_,
    Finset.disjoint_left.mpr fun x hx hy => ?_⟩
  · simp only [class1Core120, primorialBridge105, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num at hy
  · simp only [class1Core120, squareOnset121, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num at hy
  · simp only [primorialBridge105, squareOnset121, Finset.mem_singleton] at hx hy
    linarith

private lemma class3_hybrid_partition :
    Finset.Icc 114 126 = class1Core120 ∪ (primorialBridge105 ∪ squareOnset121) := by
  ext x
  constructor
  · intro hx
    rcases mem_Icc_114_126_cases hx with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [class1Core120, primorialBridge105, squareOnset121]
  · intro hx
    simp only [class1Core120, primorialBridge105, squareOnset121, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl <;>
      exact Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩

private lemma class1Core120_b_pulse_cert :
    ∀ x ∈ class1Core120,
      (b_pulse_z x 2 = 1 ∨ b_pulse_z x 3 = 1 ∨ b_pulse_z x 5 = 1) ∧
      (x ≠ 120 →
        2 ≤ Int.natAbs ((x : ℤ) - 120) ∧
        b_pulse_z 120 (Int.natAbs ((x : ℤ) - 120)) = 1 ∧
        b_pulse_z x (Int.natAbs ((x : ℤ) - 120)) = 1) := by
  intro x hx
  simp only [class1Core120, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Or.inl (by norm_num [b_pulse_z]), fun _ => by norm_num [b_pulse_z]⟩
  · refine ⟨Or.inr (Or.inr (by norm_num [b_pulse_z])), fun _ => by norm_num [b_pulse_z]⟩
  · refine ⟨Or.inl (by norm_num [b_pulse_z]), fun _ => by norm_num [b_pulse_z]⟩
  · refine ⟨Or.inr (Or.inl (by norm_num [b_pulse_z])), fun _ => by norm_num [b_pulse_z]⟩
  · refine ⟨Or.inl (by norm_num [b_pulse_z]), fun _ => by norm_num [b_pulse_z]⟩
  · refine ⟨Or.inl (by norm_num [b_pulse_z]), fun hne => absurd rfl hne⟩
  · refine ⟨Or.inl (by norm_num [b_pulse_z]), fun _ => by norm_num [b_pulse_z]⟩
  · refine ⟨Or.inr (Or.inl (by norm_num [b_pulse_z])), fun _ => by norm_num [b_pulse_z]⟩
  · refine ⟨Or.inl (by norm_num [b_pulse_z]), fun _ => by norm_num [b_pulse_z]⟩
  · refine ⟨Or.inr (Or.inr (by norm_num [b_pulse_z])), fun _ => by norm_num [b_pulse_z]⟩
  · refine ⟨Or.inl (by norm_num [b_pulse_z]), fun _ => by norm_num [b_pulse_z]⟩

/-- **Constructive `105 / 120 / 121` Class-3 Hybrid Gap `113..127` Theorem (`R12-POS-GB1`):**
    Certifies via `#016` `b_pulse_z` that `113` and `127` are prime while all `13` interior
    integers `114..126` split disjointly into `11` slots from `5! = 120` (`{2, 3, 5}`),
    `1` slot (`119 = 105 + 14`) from `7` (`105 = 3 * 5 * 7`), and `1` slot (`121 = 11^2`)
    from the square onset of `11`. -/
theorem class3_hybrid_105_120_121_gap_113_127 :
    Nat.Prime 113 ∧
    Nat.Prime 127 ∧
    (120 = Nat.factorial 5 ∧ 120 = korial 2 4 ∧ 120 = korial 1 5 ∧ 105 = 3 * 5 * 7 ∧ 121 = 11 ^ 2) ∧
    (Disjoint class1Core120 primorialBridge105 ∧
      Disjoint class1Core120 squareOnset121 ∧
      Disjoint primorialBridge105 squareOnset121) ∧
    Finset.Icc 114 126 = class1Core120 ∪ (primorialBridge105 ∪ squareOnset121) ∧
    (class1Core120.card = 11 ∧ primorialBridge105.card = 1 ∧
      squareOnset121.card = 1 ∧ (Finset.Icc 114 126).card = 13) ∧
    (∀ x ∈ class1Core120,
      (b_pulse_z x 2 = 1 ∨ b_pulse_z x 3 = 1 ∨ b_pulse_z x 5 = 1) ∧
      (x ≠ 120 →
        2 ≤ Int.natAbs ((x : ℤ) - 120) ∧
        b_pulse_z 120 (Int.natAbs ((x : ℤ) - 120)) = 1 ∧
        b_pulse_z x (Int.natAbs ((x : ℤ) - 120)) = 1)) ∧
    (119 = 105 + 14 ∧ b_pulse_z 105 7 = 1 ∧ b_pulse_z 119 7 = 1 ∧ b_pulse_z 119 17 = 1 ∧
      b_pulse_z 119 2 = 0 ∧ b_pulse_z 119 3 = 0 ∧ b_pulse_z 119 5 = 0) ∧
    (b_pulse_z 121 11 = 1 ∧ b_pulse_z 121 2 = 0 ∧ b_pulse_z 121 3 = 0 ∧
      b_pulse_z 121 5 = 0 ∧ b_pulse_z 121 7 = 0) ∧
    (∀ x ∈ Finset.Icc 114 126,
      ¬ (b_pulse_z x 2 = 0 ∧ b_pulse_z x 3 = 0 ∧ b_pulse_z x 5 = 0 ∧
         b_pulse_z x 7 = 0 ∧ b_pulse_z x 11 = 0)) := by
  have hdisj := class3_hybrid_disjoint
  have hpart := class3_hybrid_partition
  have hcard11 : class1Core120.card = 11 := by
    unfold class1Core120
    repeat (rw [Finset.card_insert_of_notMem (by simp)])
    rw [Finset.card_singleton]
  have hcard13 : (Finset.Icc 114 126).card = 13 := by norm_num [Nat.card_Icc]
  have hno_surv : ∀ x ∈ Finset.Icc 114 126,
      ¬ (b_pulse_z x 2 = 0 ∧ b_pulse_z x 3 = 0 ∧ b_pulse_z x 5 = 0 ∧
         b_pulse_z x 7 = 0 ∧ b_pulse_z x 11 = 0) := by
    intro x hx hzero
    rcases mem_Icc_114_126_cases hx with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [b_pulse_z] at hzero
  refine ⟨by norm_num, by norm_num, ?_, hdisj, hpart,
    ⟨hcard11, Finset.card_singleton 119, Finset.card_singleton 121, hcard13⟩,
    class1Core120_b_pulse_cert, by norm_num [b_pulse_z], by norm_num [b_pulse_z], hno_surv⟩
  unfold korial
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [Nat.factorial]

-- ============================================================================
-- Section 2: Half-Factorial K-orial Parity & Channel-Isolation Switches
-- ============================================================================

/-- Half-factorial K-orial identities and length-3 mod-12 parity switches. -/
theorem korial_halfFactorial_and_parity_switches :
    korial 4 4 = 840 ∧
    (korial 4 4 * Nat.factorial 3 = Nat.factorial 7 ∧ b_pulse_z (korial 4 4) 210 = 1) ∧
    korial 20 3 = 9240 ∧
    (korial 20 3 = 4 * 2310 ∧ b_pulse_z (korial 20 3) 2310 = 1 ∧ korial 17 3 = 5814) ∧
    korial 17 3 % 12 = 6 ∧
    korial 11 3 = 1716 ∧
    korial 11 3 % 12 = 0 := by
  unfold korial
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [b_pulse_z, Nat.factorial]

/-- Signed `#016` division-difference pulse on `ℤ`. -/
def bPulseSigned (q n : ℤ) : ℤ := n / q - (n - 1) / q

/-- Zero-mean signed channel-isolation pulse `wOrthZ q n = q * bPulseSigned q n - 1`. -/
def wOrthZ (q : ℕ) (n : ℤ) : ℤ := (q : ℤ) * bPulseSigned (q : ℤ) n - 1

private theorem bPulseSigned_of_dvd {q n : ℤ} (hq : 1 ≤ q) (hdvd : q ∣ n) :
    bPulseSigned q n = 1 := by
  rcases hdvd with ⟨k, rfl⟩
  have h1 : (q * k) / q = k := Int.mul_ediv_cancel_left k (by linarith)
  have h2 : (q * k - 1) / q = k - 1 := by
    have hrew : q * k - 1 = (q - 1) + q * (k - 1) := by ring
    rw [hrew, Int.add_mul_ediv_left _ _ (by linarith),
      Int.ediv_eq_zero_of_lt (by linarith) (by linarith), zero_add]
  unfold bPulseSigned
  rw [h1, h2]
  ring

private theorem bPulseSigned_of_not_dvd {q n : ℤ} (hq : 1 ≤ q) (hndvd : ¬ q ∣ n) :
    bPulseSigned q n = 0 := by
  have hmod_ne : n % q ≠ 0 := fun hz => hndvd (Int.dvd_of_emod_eq_zero hz)
  have hmod_nn : 0 ≤ n % q := Int.emod_nonneg n (by linarith)
  have hmod_lt : n % q < q := Int.emod_lt_of_pos n (by linarith)
  have hmod_pos : 1 ≤ n % q := by
    rcases lt_or_eq_of_le hmod_nn with hlt | heq
    · exact hlt
    · exact False.elim (hmod_ne heq.symm)
  have hdm : q * (n / q) + n % q = n := Int.mul_ediv_add_emod n q
  have hrew : n - 1 = (n % q - 1) + q * (n / q) := by linarith
  have h2 : (n - 1) / q = n / q := by
    rw [hrew, Int.add_mul_ediv_left _ _ (by linarith),
      Int.ediv_eq_zero_of_lt (by linarith) (by linarith), zero_add]
  unfold bPulseSigned
  rw [h2, sub_self]

theorem bPulseSigned_eq_one_iff_dvd {q : ℤ} (hq : 1 ≤ q) (n : ℤ) :
    bPulseSigned q n = 1 ↔ q ∣ n := by
  by_cases hd : q ∣ n
  · rw [bPulseSigned_of_dvd hq hd]; exact ⟨fun _ => hd, fun _ => rfl⟩
  · rw [bPulseSigned_of_not_dvd hq hd]; exact ⟨fun h => absurd h (by norm_num), fun h => absurd h hd⟩

theorem bPulseSigned_eq_zero_iff_not_dvd {q : ℤ} (hq : 1 ≤ q) (n : ℤ) :
    bPulseSigned q n = 0 ↔ ¬ q ∣ n := by
  by_cases hd : q ∣ n
  · rw [bPulseSigned_of_dvd hq hd]; exact ⟨fun h => absurd h (by norm_num), fun h => absurd hd h⟩
  · rw [bPulseSigned_of_not_dvd hq hd]; exact ⟨fun _ => hd, fun _ => rfl⟩

theorem wOrthZ_eq_ite {q : ℕ} (hq : 1 ≤ q) (n : ℤ) :
    wOrthZ q n = if (q : ℤ) ∣ n then (q : ℤ) - 1 else -1 := by
  have hqz : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  unfold wOrthZ
  by_cases hd : (q : ℤ) ∣ n
  · simp [hd, bPulseSigned_of_dvd hqz hd]
  · simp [hd, bPulseSigned_of_not_dvd hqz hd]

private lemma unique_hit_in_range {q A : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime A q) (c : ℤ) :
    ∃ k₀ ∈ Finset.range q, ∀ k ∈ Finset.range q, ((q : ℤ) ∣ c + (k : ℤ) * (A : ℤ)) ↔ k = k₀ := by
  have hqz : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hbez : (1 : ℤ) = (A : ℤ) * Nat.gcdA A q + (q : ℤ) * Nat.gcdB A q := by
    have hg := Nat.gcd_eq_gcd_ab A q
    rw [hcop.gcd_eq_one, Nat.cast_one] at hg
    exact hg
  let x : ℤ := -c * Nat.gcdA A q
  let k₀ : ℕ := (x % (q : ℤ)).toNat
  have hk₀_cast : (k₀ : ℤ) = x % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg x (by linarith))
  have hk₀_lt : k₀ < q := by exact_mod_cast (hk₀_cast ▸ Int.emod_lt_of_pos x hqz)
  have hk₀_mem : k₀ ∈ Finset.range q := Finset.mem_range.mpr hk₀_lt
  have hk₀_dvd : (q : ℤ) ∣ c + (k₀ : ℤ) * (A : ℤ) := by
    have hdm := Int.mul_ediv_add_emod x (q : ℤ)
    have hid : c + (k₀ : ℤ) * (A : ℤ) = (q : ℤ) * (c * Nat.gcdB A q - (x / (q : ℤ)) * (A : ℤ)) := by
      have hc1 : c * 1 = c * ((A : ℤ) * Nat.gcdA A q + (q : ℤ) * Nat.gcdB A q) := by rw [← hbez]
      have hk_eq : (k₀ : ℤ) = -c * Nat.gcdA A q - (q : ℤ) * (x / (q : ℤ)) := by
        rw [hk₀_cast]; linarith
      rw [hk_eq]
      linarith
    exact ⟨_, hid⟩
  refine ⟨k₀, hk₀_mem, fun k hk => ⟨fun hkd => ?_, fun hkeq => hkeq ▸ hk₀_dvd⟩⟩
  have hdiff : (q : ℤ) ∣ ((k : ℤ) - (k₀ : ℤ)) * (A : ℤ) := by
    have heq : ((k : ℤ) - (k₀ : ℤ)) * (A : ℤ) = (c + (k : ℤ) * (A : ℤ)) - (c + (k₀ : ℤ) * (A : ℤ)) := by
      ring
    rw [heq]
    exact dvd_sub hkd hk₀_dvd
  have hcop_z : IsCoprime (q : ℤ) (A : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
  have hq_diff : (q : ℤ) ∣ (k : ℤ) - (k₀ : ℤ) := hcop_z.dvd_of_dvd_mul_right hdiff
  have hk_lt : k < q := Finset.mem_range.mp hk
  have hkz_lt : (k : ℤ) < (q : ℤ) := by exact_mod_cast hk_lt
  have hk₀z_lt : (k₀ : ℤ) < (q : ℤ) := by exact_mod_cast hk₀_lt
  have hkz_nn : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
  have hk₀z_nn : (0 : ℤ) ≤ (k₀ : ℤ) := Int.natCast_nonneg k₀
  rcases hq_diff with ⟨m, hm⟩
  have hm_lt : m < 1 := by nlinarith
  have hm_gt : -1 < m := by nlinarith
  have hm0 : m = 0 := by linarith
  rw [hm0, mul_zero] at hm
  have hk_z : (k : ℤ) = (k₀ : ℤ) := by linarith
  exact Int.ofNat.inj hk_z

/-- General channel-isolation switch over a complete period `Finset.range q` with `Nat.Coprime A q`:
    when `q ∣ E`, the correlation sum equals `q * (q - 1)`; when `¬ q ∣ E`, it equals `-q`. -/
theorem wOrthZ_channel_isolation_sum {q A : ℕ} (hq : 2 ≤ q) (hcop : Nat.Coprime A q) (c E : ℤ) :
    ((q : ℤ) ∣ E →
      (∑ k ∈ Finset.range q, wOrthZ q (c + (k : ℤ) * (A : ℤ)) *
        wOrthZ q (E - (c + (k : ℤ) * (A : ℤ)))) = (q : ℤ) * ((q : ℤ) - 1)) ∧
    (¬ (q : ℤ) ∣ E →
      (∑ k ∈ Finset.range q, wOrthZ q (c + (k : ℤ) * (A : ℤ)) *
        wOrthZ q (E - (c + (k : ℤ) * (A : ℤ)))) = -(q : ℤ)) := by
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq
  obtain ⟨k₀, hk₀_mem, hk₀_iff⟩ := unique_hit_in_range hq1 hcop c
  obtain ⟨k₁, hk₁_mem, hk₁_iff⟩ := unique_hit_in_range hq1 hcop (c - E)
  have hk₁_sub : ∀ k ∈ Finset.range q, ((q : ℤ) ∣ E - (c + (k : ℤ) * (A : ℤ))) ↔ k = k₁ := by
    intro k hk
    have hd : ((q : ℤ) ∣ E - (c + (k : ℤ) * (A : ℤ))) ↔ ((q : ℤ) ∣ (c - E) + (k : ℤ) * (A : ℤ)) := by
      have hneg : (c - E) + (k : ℤ) * (A : ℤ) = -(E - (c + (k : ℤ) * (A : ℤ))) := by ring
      rw [hneg, dvd_neg]
    exact hd.trans (hk₁_iff k hk)
  let f : ℕ → ℤ := fun k => wOrthZ q (c + (k : ℤ) * (A : ℤ)) * wOrthZ q (E - (c + (k : ℤ) * (A : ℤ)))
  have hf_val : ∀ k ∈ Finset.range q,
      f k = if k = k₀ then (if k = k₁ then ((q : ℤ) - 1) * ((q : ℤ) - 1) else -((q : ℤ) - 1))
            else (if k = k₁ then -((q : ℤ) - 1) else 1) := by
    intro k hk
    dsimp only [f]
    rw [wOrthZ_eq_ite hq1, wOrthZ_eq_ite hq1, if_congr (hk₀_iff k hk) rfl rfl,
      if_congr (hk₁_sub k hk) rfl rfl]
    split_ifs <;> ring
  have hsum_eq :
      (∑ k ∈ Finset.range q, f k) =
        ∑ k ∈ Finset.range q,
          (if k = k₀ then (if k = k₁ then ((q : ℤ) - 1) * ((q : ℤ) - 1) else -((q : ℤ) - 1))
           else (if k = k₁ then -((q : ℤ) - 1) else 1)) :=
    Finset.sum_congr rfl hf_val
  constructor
  · intro hE
    have hk_eq : k₀ = k₁ := by
      refine (hk₁_sub k₀ hk₀_mem).mp ?_
      have hd₀ := (hk₀_iff k₀ hk₀_mem).mpr rfl
      exact dvd_sub hE hd₀
    rw [hsum_eq]
    have hsplit : ∀ k ∈ Finset.range q,
        (if k = k₀ then (if k = k₁ then ((q : ℤ) - 1) * ((q : ℤ) - 1) else -((q : ℤ) - 1))
         else (if k = k₁ then -((q : ℤ) - 1) else 1)) =
        1 + if k = k₀ then ((q : ℤ) - 1) * ((q : ℤ) - 1) - 1 else 0 := by
      intro k _
      subst hk_eq
      by_cases hkk : k = k₀ <;> simp [hkk]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, Finset.sum_ite_eq']
    simp only [hk₀_mem, ite_true]
    ring
  · intro hnE
    have hk_ne : k₀ ≠ k₁ := by
      intro heq
      have hd₀ := (hk₀_iff k₀ hk₀_mem).mpr rfl
      have hd₁ := (hk₁_sub k₁ hk₁_mem).mpr rfl
      rw [← heq] at hd₁
      have hsumE : (q : ℤ) ∣ (c + (k₀ : ℤ) * (A : ℤ)) + (E - (c + (k₀ : ℤ) * (A : ℤ))) :=
        dvd_add hd₀ hd₁
      ring_nf at hsumE
      exact hnE hsumE
    rw [hsum_eq]
    have hsplit : ∀ k ∈ Finset.range q,
        (if k = k₀ then (if k = k₁ then ((q : ℤ) - 1) * ((q : ℤ) - 1) else -((q : ℤ) - 1))
         else (if k = k₁ then -((q : ℤ) - 1) else 1)) =
        1 + (if k = k₀ then -((q : ℤ) - 1) - 1 else 0) +
          (if k = k₁ then -((q : ℤ) - 1) - 1 else 0) := by
      intro k _
      by_cases hk0 : k = k₀
      · subst hk0; simp [hk_ne]; ring
      · by_cases hk1 : k = k₁
        · subst hk1; simp [hk0]; ring
        · simp [hk0, hk1]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [hk₀_mem, hk₁_mem, ite_true]
    ring

/-- Concrete `K(4, 4) = 840, q = 11` channel-isolation switch: `E = 720 → -11`, `E = 770 → 110`. -/
theorem korial_840_q11_channel_isolation_switch :
    korial 4 4 = 840 ∧
    Nat.Coprime 840 11 ∧
    (∑ k ∈ Finset.range 11,
      wOrthZ 11 (100 + (k : ℤ) * 840) * wOrthZ 11 (720 - (100 + (k : ℤ) * 840))) = -11 ∧
    (∑ k ∈ Finset.range 11,
      wOrthZ 11 (100 + (k : ℤ) * 840) * wOrthZ 11 (770 - (100 + (k : ℤ) * 840))) = 110 := by
  have hk840 : korial 4 4 = 840 := korial_halfFactorial_and_parity_switches.1
  have hcop : Nat.Coprime 840 11 := by norm_num
  have h720 : ¬ (11 : ℤ) ∣ 720 := by
    rintro ⟨m, hm⟩
    have hm1 : m ≤ 65 := by linarith
    have hm2 : 66 ≤ m := by linarith
    linarith
  have h770 : (11 : ℤ) ∣ 770 := ⟨70, by norm_num⟩
  have hs := fun E => wOrthZ_channel_isolation_sum (q := 11) (A := 840) (by norm_num) hcop 100 E
  refine ⟨hk840, hcop, ?_, ?_⟩
  · simpa using (hs 720).2 h720
  · simpa using (hs 770).1 h770

-- ============================================================================
-- Section 3: Exact Discrete `Δ³` Newton Shadow Bomb & Squared-Gear Congruence
-- ============================================================================

/-- **Exact Discrete `Δ³` Newton Shadow Bomb Theorem (`R12-POS-CAY1`):**
    For all `D A r : ℤ` and `j : ℕ`, the quadratic wave-track `t ↦ D * (A * t + r)^2`
    satisfies `Δ¹ = D A (2 A j + A + 2 r)`, constant `Δ² = 2 D A^2`, and `Δ³ = 0`. -/
theorem shadowBomb_iterFwdDiff3_zero (D A r : ℤ) (j : ℕ) :
    iterFwdDiff 1 (fun t => D * (A * (t : ℤ) + r) ^ 2) j = D * A * (2 * A * (j : ℤ) + A + 2 * r) ∧
    iterFwdDiff 2 (fun t => D * (A * (t : ℤ) + r) ^ 2) j = 2 * D * A ^ 2 ∧
    iterFwdDiff 3 (fun t => D * (A * (t : ℤ) + r) ^ 2) j = 0 := by
  simp only [iterFwdDiff, ZeroOracleShadowWeaveAndKorialCalculusBridge.fwdDiff]
  push_cast
  exact ⟨by ring, by ring, by ring⟩

/-- Reflected square-gear phase stepper `u' = p^2 * u + (1 - p^2) * E`. -/
def squaredGearStep (p : ℕ) (E u : ℤ) : ℤ :=
  (p : ℤ) ^ 2 * u + (1 - (p : ℤ) ^ 2) * E

/-- Iterated `k`-step squared-gear orbit `u_k`. -/
def squaredGearOrbit (p : ℕ) (E u₀ : ℤ) : ℕ → ℤ
  | 0 => u₀
  | k + 1 => squaredGearStep p E (squaredGearOrbit p E u₀ k)

theorem squaredGearStep_sHat_bridge (p : ℕ) (E x : ℤ) :
    4 * squaredGearStep p E (E - x) =
      4 * E - (sHat (x - (p : ℤ) ^ 2) (x + (p : ℤ) ^ 2) - 2 * x) := by
  have h4 := four_mul_eq_sHat_sub ((p : ℤ) ^ 2) x
  unfold squaredGearStep
  linarith

theorem squaredGearStep_congruence_and_orbit (p : ℕ) (E u₀ q : ℤ) :
    (squaredGearStep p E u₀ - E = (p : ℤ) ^ 2 * (u₀ - E)) ∧
    (∀ x : ℤ, squaredGearStep p E (E - x) = E - (p : ℤ) ^ 2 * x) ∧
    (squaredGearStep p E u₀ ≡ (p : ℤ) ^ 2 * u₀ + (1 - (p : ℤ) ^ 2) * E [ZMOD q]) ∧
    (∀ k : ℕ, squaredGearOrbit p E u₀ k - E = (p : ℤ) ^ (2 * k) * (u₀ - E)) ∧
    (∀ k : ℕ, squaredGearOrbit p E u₀ k ≡
      (p : ℤ) ^ (2 * k) * u₀ + (1 - (p : ℤ) ^ (2 * k)) * E [ZMOD q]) := by
  have hstep : ∀ u : ℤ, squaredGearStep p E u - E = (p : ℤ) ^ 2 * (u - E) := fun u => by
    unfold squaredGearStep; ring
  have horb : ∀ k : ℕ, squaredGearOrbit p E u₀ k - E = (p : ℤ) ^ (2 * k) * (u₀ - E) := by
    intro k
    induction k with
    | zero => simp [squaredGearOrbit]
    | succ k ih =>
        rw [squaredGearOrbit, hstep, ih, show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
        ring
  refine ⟨hstep u₀, fun x => by unfold squaredGearStep; ring, Int.ModEq.refl _, horb, fun k => ?_⟩
  have heq : squaredGearOrbit p E u₀ k = (p : ℤ) ^ (2 * k) * u₀ + (1 - (p : ℤ) ^ (2 * k)) * E := by
    linarith [horb k]
  rw [heq]

/-- Run 12B squared-gear closed-orbit witnesses:
    `(5, 720, 13)` period `2`, `(7, 720, 17)` period `8`,
    `(11, 5040, 29)` period `14`, and `(13, 5040, 31)` period `15`. -/
theorem squaredGear_run12b_orbit_witnesses :
    squaredGearOrbit 5 720 1 2 ≡ 1 [ZMOD 13] ∧
    squaredGearOrbit 7 720 1 8 ≡ 1 [ZMOD 17] ∧
    squaredGearOrbit 11 5040 1 14 ≡ 1 [ZMOD 29] ∧
    squaredGearOrbit 13 5040 1 15 ≡ 1 [ZMOD 31] := by
  have horb := fun p E k q => (squaredGearStep_congruence_and_orbit p E 1 q).2.2.2.2 k
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (horb 5 720 2 13).trans (Int.modEq_iff_dvd.mpr ⟨34512, by norm_num⟩)
  · exact (horb 7 720 8 17).trans (Int.modEq_iff_dvd.mpr
      ⟨1405557475267200, by norm_num⟩)
  · exact (horb 11 5040 14 29).trans (Int.modEq_iff_dvd.mpr
      ⟨25057719587608608286753437479280, by norm_num⟩)
  · exact (horb 13 5040 15 31).trans (Int.modEq_iff_dvd.mpr
      ⟨425876066075873311463148344195023512, by norm_num⟩)

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Korial105120121Class3HybridAndShadowBombBridge
