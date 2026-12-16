import Goldbach.Research.ShiftedGammaPrimeRails.ShiftedGammaPrimeRails
import Goldbach.Research.PairedContinuation.KFlexpCrossoversAndKlein4Mod12Bridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

/-!
# Goldbach Shifted-Gamma Reflection Laws (`E mod 12` Universal `(A_M, B_M)` Mirror Table)

Pure discrete (`ℕ`, zero `ℝ` / `ℂ` imports, zero forbidden tokens) bridge connecting
`ShiftedGammaPrimeRails` (`A_M = ∏ (j^2 + 1)`, `B_M = ∏ (j^2 + j + 1)`) directly into
`KFlexpCrossoversAndKlein4Mod12Bridge` (`klein4_div12_reflect`, `klein4_sixMod12_reflect`)
for every even Goldbach target `E` and every prime pair `p + q = E` (`p, q > 3`):

1. **`E % 4 = 0` vs `E % 4 = 2` Universal Gaussian Law (`goldbach_gaussian_sum_of_four_dvd`,
   `goldbach_gaussian_eq_of_mod4_eq_two`):**
   - `4 ∣ E` (`E00, E04, E08`): `A_{p-1} % p + A_{q-1} % q = 4` and `p ∣ A_M ↔ ¬ q ∣ A_M` (`M ≥ max p q / 2`).
   - `E % 4 = 2` (`E02, E06, E10`): `A_{p-1} % p = A_{q-1} % q` and `p ∣ A_M ↔ q ∣ A_M`.
2. **`E % 6` Universal Eisenstein Law (`goldbach_eisenstein_law_mod6`):**
   - `E % 6 = 0` (`E00, E06`): opposite Eisenstein splitting (`B_{p-1} % p + B_{q-1} % q = 3`, `p ∣ B_M ↔ ¬ q ∣ B_M`).
   - `E % 6 = 2` (`E02, E08`): double Eisenstein-split (`B_{p-1} % p = 0 ∧ B_{q-1} % q = 0`, both divide `B_M`).
   - `E % 6 = 4` (`E04, E10` Extremis): double Eisenstein-inert (`B_{p-1} % p = 3 ∧ B_{q-1} % q = 3`, both stay
     coprime to `B_M` for **all** `M : ℕ`!).
3. **Direct `klein4_div12_reflect` & `klein4_sixMod12_reflect` Capstones:**
   - `goldbach_div12_gamma_reflection_split`: `12 ∣ E` swaps Double-Inert `R11 ↔` Double-Split `R1` and
     Gaussian `R5 ↔` Eisenstein `R7`, conserving `(A_{p-1} % p + A_{q-1} % q, B_{p-1} % p + B_{q-1} % q) = (4, 3)`.
   - `goldbach_sixMod12_gamma_reflection_split`: `E % 12 = 6` preserves Gaussian splitting while flipping
     Eisenstein splitting (`A_{p-1} % p = A_{q-1} % q` and `B_{p-1} % p + B_{q-1} % q = 3`).
4. **Extremis `E04` `R11`-Arm Filter (`goldbach_e04_r11_arm_semiprime_exclusion`):**
   On `E % 12 = 4`, every Goldbach prime pair (`p, q > 3`) is strictly `(R5, R11)` or `(R11, R5)`, and
   any `P-2` semiprime landing on the `R11` arm must fail coprimality to both `A` and `B`, whereas
   every true `R11` prime stays coprime to both `A_M` and `B_M` for all `M : ℕ`.
-/

namespace ExactFlickerTheorem.Research.ShiftedGammaPrimeRailsAndGoldbachBridge

open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KFlexpCrossoversAndKlein4Mod12Bridge

private lemma prime_gt3_mod4_cases {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    p % 4 = 1 ∨ p % 4 = 3 := by
  have hp_odd : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
    · exfalso
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h0)
      linarith
    · exact h1
  have h24 : p % 4 % 2 = p % 2 := Nat.mod_mod_of_dvd p (by norm_num)
  have hlt : p % 4 < 4 := Nat.mod_lt p (by norm_num)
  interval_cases h4 : p % 4 <;> simp_all

private lemma prime_gt3_mod3_cases {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    p % 3 = 1 ∨ p % 3 = 2 := by
  have hlt : p % 3 < 3 := Nat.mod_lt p (by norm_num)
  interval_cases h3 : p % 3
  · exfalso
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h3)
    linarith
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **Universal Gaussian Mirror Law for `4 ∣ E` (`E00`, `E04`, `E08`):**
Every Goldbach prime pair `p + q = E` (`p, q > 3`) has opposite Gaussian splitting:
`A_{p-1} % p + A_{q-1} % q = 4` and `p ∣ A_M ↔ ¬ q ∣ A_M` for all `M ≥ max p q / 2`. -/
theorem goldbach_gaussian_opposite_of_four_dvd {E p q M : ℕ} (hE : 4 ∣ E)
    (hp : p.Prime) (hp3 : 3 < p) (hq : q.Prime) (hq3 : 3 < q)
    (hsum : p + q = E) (hM : max p q / 2 ≤ M) :
    gaussianGammaProd (p - 1) % p + gaussianGammaProd (q - 1) % q = 4 ∧
    (p ∣ gaussianGammaProd M ↔ ¬ q ∣ gaussianGammaProd M) := by
  have hAp := gaussianGammaProd_mod_prime hp hp3
  have hAq := gaussianGammaProd_mod_prime hq hq3
  have hMp : p / 2 ≤ M := (Nat.div_le_div_right (le_max_left p q)).trans hM
  have hMq : q / 2 ≤ M := (Nat.div_le_div_right (le_max_right p q)).trans hM
  have hE0 : (p + q) % 4 = 0 := by rw [hsum]; exact Nat.mod_eq_zero_of_dvd hE
  rw [Nat.add_mod] at hE0
  rw [prime_dvd_gaussianGammaProd_iff hp hp3 hMp, prime_dvd_gaussianGammaProd_iff hq hq3 hMq]
  rcases prime_gt3_mod4_cases hp hp3 with hp4 | hp4 <;>
    rcases prime_gt3_mod4_cases hq hq3 with hq4 | hq4 <;>
    simp_all

/-- **Universal Gaussian Mirror Law for `E % 4 = 2` (`E02`, `E06`, `E10`):**
Every Goldbach prime pair `p + q = E` (`p, q > 3`) has identical Gaussian splitting:
`A_{p-1} % p = A_{q-1} % q` and `p ∣ A_M ↔ q ∣ A_M` for all `M ≥ max p q / 2`. -/
theorem goldbach_gaussian_same_of_mod4_eq_two {E p q M : ℕ} (hE : E % 4 = 2)
    (hp : p.Prime) (hp3 : 3 < p) (hq : q.Prime) (hq3 : 3 < q)
    (hsum : p + q = E) (hM : max p q / 2 ≤ M) :
    gaussianGammaProd (p - 1) % p = gaussianGammaProd (q - 1) % q ∧
    (p ∣ gaussianGammaProd M ↔ q ∣ gaussianGammaProd M) := by
  have hAp := gaussianGammaProd_mod_prime hp hp3
  have hAq := gaussianGammaProd_mod_prime hq hq3
  have hMp : p / 2 ≤ M := (Nat.div_le_div_right (le_max_left p q)).trans hM
  have hMq : q / 2 ≤ M := (Nat.div_le_div_right (le_max_right p q)).trans hM
  have hE2 : (p + q) % 4 = 2 := by rw [hsum]; exact hE
  rw [Nat.add_mod] at hE2
  rw [prime_dvd_gaussianGammaProd_iff hp hp3 hMp, prime_dvd_gaussianGammaProd_iff hq hq3 hMq]
  rcases prime_gt3_mod4_cases hp hp3 with hp4 | hp4 <;>
    rcases prime_gt3_mod4_cases hq hq3 with hq4 | hq4 <;>
    simp_all

/-- **Universal Eisenstein Mirror Law (`E % 6 ∈ {0, 2, 4}`):**
For every Goldbach prime pair `p + q = E` (`p, q > 3`) and `M ≥ max p q / 2`:
- `E % 6 = 0`: opposite Eisenstein splitting (`B_{p-1} % p + B_{q-1} % q = 3`, `p ∣ B_M ↔ ¬ q ∣ B_M`);
- `E % 6 = 2`: double Eisenstein-split (`B_{p-1} % p = 0 ∧ B_{q-1} % q = 0`, both divide `B_M`);
- `E % 6 = 4`: double Eisenstein-inert (`B_{p-1} % p = 3 ∧ B_{q-1} % q = 3`, both stay coprime to `B_K` for ALL `K`). -/
theorem goldbach_eisenstein_law_mod6 {E p q M : ℕ}
    (hp : p.Prime) (hp3 : 3 < p) (hq : q.Prime) (hq3 : 3 < q)
    (hsum : p + q = E) (hM : max p q / 2 ≤ M) :
    (E % 6 = 0 →
      eisensteinGammaProd (p - 1) % p + eisensteinGammaProd (q - 1) % q = 3 ∧
      (p ∣ eisensteinGammaProd M ↔ ¬ q ∣ eisensteinGammaProd M)) ∧
    (E % 6 = 2 →
      eisensteinGammaProd (p - 1) % p = 0 ∧ eisensteinGammaProd (q - 1) % q = 0 ∧
      p ∣ eisensteinGammaProd M ∧ q ∣ eisensteinGammaProd M) ∧
    (E % 6 = 4 →
      eisensteinGammaProd (p - 1) % p = 3 ∧ eisensteinGammaProd (q - 1) % q = 3 ∧
      ∀ K : ℕ, Nat.Coprime p (eisensteinGammaProd K) ∧ Nat.Coprime q (eisensteinGammaProd K)) := by
  have hBp := eisensteinGammaProd_mod_prime hp hp3
  have hBq := eisensteinGammaProd_mod_prime hq hq3
  have hMp : p / 2 ≤ M := (Nat.div_le_div_right (le_max_left p q)).trans hM
  have hMq : q / 2 ≤ M := (Nat.div_le_div_right (le_max_right p q)).trans hM
  have h36 : E % 6 % 3 = E % 3 := Nat.mod_mod_of_dvd E (by norm_num)
  refine ⟨fun h0 => ?_, fun h2 => ?_, fun h4 => ?_⟩
  · have hE3 : (p + q) % 3 = 0 := by rw [hsum, ← h36, h0]
    rw [Nat.add_mod] at hE3
    rw [prime_dvd_eisensteinGammaProd_iff hp hp3 hMp, prime_dvd_eisensteinGammaProd_iff hq hq3 hMq]
    rcases prime_gt3_mod3_cases hp hp3 with hp3' | hp3' <;>
      rcases prime_gt3_mod3_cases hq hq3 with hq3' | hq3'
    · rw [hp3', hq3'] at hE3; norm_num at hE3
    · simp [hBp, hBq, hp3', hq3']
    · simp [hBp, hBq, hp3', hq3']
    · rw [hp3', hq3'] at hE3; norm_num at hE3
  · have hE3 : (p + q) % 3 = 2 := by rw [hsum, ← h36, h2]
    rw [Nat.add_mod] at hE3
    rw [prime_dvd_eisensteinGammaProd_iff hp hp3 hMp, prime_dvd_eisensteinGammaProd_iff hq hq3 hMq]
    rcases prime_gt3_mod3_cases hp hp3 with hp3' | hp3' <;>
      rcases prime_gt3_mod3_cases hq hq3 with hq3' | hq3'
    · simp [hBp, hBq, hp3', hq3']
    · rw [hp3', hq3'] at hE3; norm_num at hE3
    · rw [hp3', hq3'] at hE3; norm_num at hE3
    · rw [hp3', hq3'] at hE3; norm_num at hE3
  · have hE3 : (p + q) % 3 = 1 := by rw [hsum, ← h36, h4]
    rw [Nat.add_mod] at hE3
    rcases prime_gt3_mod3_cases hp hp3 with hp3' | hp3' <;>
      rcases prime_gt3_mod3_cases hq hq3 with hq3' | hq3'
    · rw [hp3', hq3'] at hE3; norm_num at hE3
    · rw [hp3', hq3'] at hE3; norm_num at hE3
    · rw [hp3', hq3'] at hE3; norm_num at hE3
    · refine ⟨by simp [hBp, hp3'], by simp [hBq, hq3'], fun K => ?_⟩
      exact ⟨hp.coprime_iff_not_dvd.mpr (prime_not_dvd_eisensteinGammaProd_of_mod3_ne_one hp hp3 (by linarith)),
        hq.coprime_iff_not_dvd.mpr (prime_not_dvd_eisensteinGammaProd_of_mod3_ne_one hq hq3 (by linarith))⟩

/-- **Goldbach `12 ∣ E` (`E00`) Shifted-Gamma Reflection Capstone (`klein4_div12_reflect` Bridge):**
Reflection `p ↦ E - p = q` swaps Double-Inert `R11 ↔` Double-Split `R1` and Gaussian `R5 ↔` Eisenstein `R7`,
conserving the exact shifted-Gamma residue sum `(A_{p-1} % p + A_{q-1} % q, B_{p-1} % p + B_{q-1} % q) = (4, 3)`. -/
theorem goldbach_div12_gamma_reflection_split {E p q M : ℕ} (hE : 12 ∣ E)
    (hp : p.Prime) (hp3 : 3 < p) (hq : q.Prime) (hq3 : 3 < q)
    (hsum : p + q = E) (hM : max p q / 2 ≤ M) :
    ((q % 12 = 1 ↔ p % 12 = 11) ∧ (q % 12 = 11 ↔ p % 12 = 1) ∧
     (q % 12 = 5 ↔ p % 12 = 7) ∧ (q % 12 = 7 ↔ p % 12 = 5)) ∧
    gaussianGammaProd (p - 1) % p + gaussianGammaProd (q - 1) % q = 4 ∧
    eisensteinGammaProd (p - 1) % p + eisensteinGammaProd (q - 1) % q = 3 ∧
    (p ∣ gaussianGammaProd M ↔ ¬ q ∣ gaussianGammaProd M) ∧
    (p ∣ eisensteinGammaProd M ↔ ¬ q ∣ eisensteinGammaProd M) := by
  have hp_lt : p < E := by linarith
  have hq_eq : E - p = q := Nat.sub_eq_of_eq_add (by linarith)
  have hklein := (klein4_div12_reflect hE hp_lt).2.1
  rw [hq_eq] at hklein
  have hG := goldbach_gaussian_opposite_of_four_dvd (dvd_trans (show 4 ∣ 12 by norm_num) hE)
    hp hp3 hq hq3 hsum hM
  have hE6 : E % 6 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (show 6 ∣ 12 by norm_num) hE)
  have hB := (goldbach_eisenstein_law_mod6 hp hp3 hq hq3 hsum hM).1 hE6
  exact ⟨hklein, hG.1, hB.1, hG.2, hB.2⟩

/-- **Goldbach `E % 12 = 6` (`E06`) Shifted-Gamma Reflection Capstone (`klein4_sixMod12_reflect` Bridge):**
Reflection `p ↦ E - p = q` swaps `R1 ↔ R5` and `R7 ↔ R11`, keeping Gaussian splitting **invariant**
(`A_{p-1} % p = A_{q-1} % q`) while flipping Eisenstein splitting (`B_{p-1} % p + B_{q-1} % q = 3`). -/
theorem goldbach_sixMod12_gamma_reflection_split {E p q M : ℕ} (hE : E % 12 = 6)
    (hp : p.Prime) (hp3 : 3 < p) (hq : q.Prime) (hq3 : 3 < q)
    (hsum : p + q = E) (hM : max p q / 2 ≤ M) :
    ((q % 12 = 1 ↔ p % 12 = 5) ∧ (q % 12 = 5 ↔ p % 12 = 1) ∧
     (q % 12 = 7 ↔ p % 12 = 11) ∧ (q % 12 = 11 ↔ p % 12 = 7)) ∧
    gaussianGammaProd (p - 1) % p = gaussianGammaProd (q - 1) % q ∧
    eisensteinGammaProd (p - 1) % p + eisensteinGammaProd (q - 1) % q = 3 ∧
    (p ∣ gaussianGammaProd M ↔ q ∣ gaussianGammaProd M) ∧
    (p ∣ eisensteinGammaProd M ↔ ¬ q ∣ eisensteinGammaProd M) := by
  have hp_lt : p < E := by linarith
  have hq_eq : E - p = q := Nat.sub_eq_of_eq_add (by linarith)
  have hklein := (klein4_sixMod12_reflect hE hp_lt).2.1
  rw [hq_eq] at hklein
  have hE4 : E % 4 = 2 := by
    have h := Nat.mod_mod_of_dvd E (show 4 ∣ 12 by norm_num)
    rw [hE] at h; norm_num at h; exact h.symm
  have hE6 : E % 6 = 0 := by
    have h := Nat.mod_mod_of_dvd E (show 6 ∣ 12 by norm_num)
    rw [hE] at h; norm_num at h; exact h.symm
  have hG := goldbach_gaussian_same_of_mod4_eq_two hE4 hp hp3 hq hq3 hsum hM
  have hB := (goldbach_eisenstein_law_mod6 hp hp3 hq hq3 hsum hM).1 hE6
  exact ⟨hklein, hG.1, hB.1, hG.2, hB.2⟩

/-- **Extremis `E04` (`E % 12 = 4`) Pure `(R5, R11)` Lock & `R11`-Arm Semiprime Exclusion:**
1. Every Goldbach prime pair `p + q = E` (`p, q > 3`) MUST lie on `(R5, R11)` or `(R11, R5)`.
2. Every `R11` arm slot `x = a * b` (`a, b > 3` prime) has its mirror `E - x` on rail `R5` and
   is forcibly detected by **both** `A_{max(a,b)/2}` and `B_{max(a,b)/2}`, unlike any true `R11`
   prime which stays coprime to both forever. -/
theorem goldbach_e04_r11_arm_lock_and_semiprime_exclusion {E : ℕ} (hE : E % 12 = 4) :
    (∀ p q : ℕ, p.Prime → 3 < p → q.Prime → 3 < q → p + q = E →
      (p % 12 = 5 ∧ q % 12 = 11) ∨ (p % 12 = 11 ∧ q % 12 = 5)) ∧
    (∀ a b : ℕ, a.Prime → 3 < a → b.Prime → 3 < b → a * b < E → (a * b) % 12 = 11 →
      (E - a * b) % 12 = 5 ∧
      ¬ Nat.Coprime (a * b) (gaussianGammaProd (max a b / 2)) ∧
      ¬ Nat.Coprime (a * b) (eisensteinGammaProd (max a b / 2))) := by
  constructor
  · intro p q hp hp3 hq hq3 hsum
    have h4 : (p + q) % 12 = 4 := by rw [hsum]; exact hE
    rw [Nat.add_mod] at h4
    have hp12 : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
      have h2 := Nat.mod_mod_of_dvd p (show 2 ∣ 12 by norm_num)
      have h3 := Nat.mod_mod_of_dvd p (show 3 ∣ 12 by norm_num)
      have hp2 : p % 2 = 1 := (Nat.mod_two_eq_zero_or_one p).resolve_left fun h0 => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h0); linarith
      have hp3' : p % 3 ≠ 0 := fun h0 => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0); linarith
      have hlt : p % 12 < 12 := Nat.mod_lt p (by norm_num)
      interval_cases hm : p % 12 <;> simp_all
    have hq12 : q % 12 = 1 ∨ q % 12 = 5 ∨ q % 12 = 7 ∨ q % 12 = 11 := by
      have h2 := Nat.mod_mod_of_dvd q (show 2 ∣ 12 by norm_num)
      have h3 := Nat.mod_mod_of_dvd q (show 3 ∣ 12 by norm_num)
      have hq2 : q % 2 = 1 := (Nat.mod_two_eq_zero_or_one q).resolve_left fun h0 => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (Nat.dvd_of_mod_eq_zero h0); linarith
      have hq3' : q % 3 ≠ 0 := fun h0 => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h0); linarith
      have hlt : q % 12 < 12 := Nat.mod_lt q (by norm_num)
      interval_cases hm : q % 12 <;> simp_all
    rcases hp12 with hp12 | hp12 | hp12 | hp12 <;>
      rcases hq12 with hq12 | hq12 | hq12 | hq12 <;>
      simp_all
  · intro a b ha ha3 hb hb3 hlt h11
    have hsplit := r11_semiprime_forced_gamma_split ha ha3 hb hb3 h11
    have hsub : (E - a * b) % 12 = 5 := by
      have hadd : (E - a * b) + a * b = E := Nat.sub_add_cancel (le_of_lt hlt)
      have hmod := congrArg (· % 12) hadd
      rw [hE, Nat.add_mod, h11] at hmod
      have hlt12 : (E - a * b) % 12 < 12 := Nat.mod_lt _ (by norm_num)
      interval_cases hm : (E - a * b) % 12 <;> simp_all
    exact ⟨hsub, hsplit.2.1, hsplit.2.2⟩

end ExactFlickerTheorem.Research.ShiftedGammaPrimeRailsAndGoldbachBridge
