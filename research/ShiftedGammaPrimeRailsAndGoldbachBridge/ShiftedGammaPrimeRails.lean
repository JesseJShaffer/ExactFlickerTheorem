import ExactSpecies.FourRailPrimeSpecies
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

/-!
# Shifted-Gamma Prime Rails (`A_M`, `B_M`), Exact Mod-`p` Fingerprints & Simultaneous Primorial Split

Pure discrete (`ℕ` / `ZMod`, zero `ℝ` / `ℂ` imports, zero `QuadraticReciprocity` / Gauss-sum
dependencies, zero forbidden tokens) formalization of the three-ruler shifted-Gamma construction
(`P_M(z) = ∏_{j=1}^M (j - z)` evaluated at `z = 0`, `z = i`, and `z = ρ = e^{2πi/3}`):

1. **Pure-`ℕ` Shifted-Gamma Integer Products (`gaussianGammaProd`, `eisensteinGammaProd`):**
   `A_M = ∏_{j=1}^M (j^2 + 1)` and `B_M = ∏_{j=1}^M (j^2 + j + 1)`.
2. **Exact Full-Product Mod-`p` Residue Table (`gaussianGammaProd_mod_prime`, `eisensteinGammaProd_mod_prime`,
   `shiftedGamma_fourRail_fingerprint`):**
   Using a self-contained quadratic extension `QuadExt p c₁ c₀` over `ZMod p` (zero `ℝ`/`ℂ`) and the
   monic polynomial identity `∏_{a ≠ 0} (X - C a) = X^(p - 1) - 1`, proves for every prime `p > 3`:
   - `R1  (p % 12 = 1)`: `(A_{p-1} % p, B_{p-1} % p) = (0, 0)`
   - `R5  (p % 12 = 5)`: `(A_{p-1} % p, B_{p-1} % p) = (0, 3)`
   - `R7  (p % 12 = 7)`: `(A_{p-1} % p, B_{p-1} % p) = (4, 0)`
   - `R11 (p % 12 = 11)`: `(A_{p-1} % p, B_{p-1} % p) = (4, 3)`.
3. **Half-Cutoff Root Splitting (`prime_dvd_gaussianGammaProd_iff`, `prime_dvd_eisensteinGammaProd_iff`):**
   Because modular roots pair via `j ↔ p - j` and `j ↔ p - 1 - j`, proves for every prime `p > 3` and
   every `M ≥ p / 2`: `p ∣ A_M ↔ p % 4 = 1` and `p ∣ B_M ↔ p % 3 = 1`.
4. **Simultaneous Primorial 4-Rail Partition (`shiftedGamma_primorial_fourRail_partition`):**
   For any finite set `S` of primes in `(3, L]` with product `W = ∏ p ∈ S, p` and `M = L / 2`,
   `G = gcd(W, A_M)`, `E = gcd(W, B_M)`, `C = gcd(G, E)` satisfy
   `(C, G/C, E/C, W/lcm(G, E)) = (W_1, W_5, W_7, W_11)` with pairwise coprimality and `W_1 W_5 W_7 W_11 = W`.
5. **`R11` Double-Inertness & `P-2` Forced Double-Splitting (`r11_prime_coprime_gammaProds`,
   `r11_semiprime_forced_gamma_split`):**
   Every `R11` prime stays coprime to `A_M` and `B_M` for all `M : ℕ`, whereas every `P-2` semiprime
   `x = p * q` (`p, q > 3` prime) on rail `R11` is forced into `(R1, R11)` or `(R5, R7)` and must
   share nontrivial common factors with **both** `A_{max(p,q)/2}` **and** `B_{max(p,q)/2}`.
-/

namespace ExactFlickerTheorem.Research.ShiftedGammaPrimeRailsAndGoldbachBridge

open Finset
open ExactFlickerTheorem.ExactSpecies.FourRailPrimeSpecies

/-- Gaussian shifted-Gamma integer product `A_M = |P_M(i)|^2 = ∏_{j=1}^M (j^2 + 1)`. -/
def gaussianGammaProd (M : ℕ) : ℕ :=
  ∏ j ∈ Finset.Icc 1 M, (j ^ 2 + 1)

/-- Eisenstein shifted-Gamma integer product `B_M = |P_M(ρ)|^2 = ∏_{j=1}^M (j^2 + j + 1)`. -/
def eisensteinGammaProd (M : ℕ) : ℕ :=
  ∏ j ∈ Finset.Icc 1 M, (j ^ 2 + j + 1)

theorem gaussianGammaProd_pos (M : ℕ) : 0 < gaussianGammaProd M :=
  Finset.prod_pos fun _ _ => Nat.succ_pos _

theorem eisensteinGammaProd_pos (M : ℕ) : 0 < eisensteinGammaProd M :=
  Finset.prod_pos fun _ _ => Nat.succ_pos _

theorem gaussianGammaProd_dvd_of_le {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    gaussianGammaProd M₁ ∣ gaussianGammaProd M₂ :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right h)

theorem eisensteinGammaProd_dvd_of_le {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    eisensteinGammaProd M₁ ∣ eisensteinGammaProd M₂ :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right h)

/-! ### Section 1: Pure `ZMod p` Quadratic Extension `QuadExt p c₁ c₀` (Zero `ℝ` / `ℂ`) -/

/-- Pure finite quadratic ring `(ZMod p)[α] / (α^2 - c₁ α - c₀)` represented explicitly as pairs. -/
private structure QuadExt (p : ℕ) (c₁ c₀ : ZMod p) where
  re : ZMod p
  im : ZMod p

namespace QuadExt

variable {p : ℕ} {c₁ c₀ : ZMod p}

@[ext]
private lemma ext {z w : QuadExt p c₁ c₀} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; simp_all

private instance : Zero (QuadExt p c₁ c₀) := ⟨⟨0, 0⟩⟩
private instance : One (QuadExt p c₁ c₀) := ⟨⟨1, 0⟩⟩
private instance : Add (QuadExt p c₁ c₀) := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
private instance : Neg (QuadExt p c₁ c₀) := ⟨fun z => ⟨-z.re, -z.im⟩⟩
private instance : Mul (QuadExt p c₁ c₀) :=
  ⟨fun z w => ⟨z.re * w.re + c₀ * z.im * w.im, z.re * w.im + z.im * w.re + c₁ * z.im * w.im⟩⟩

private lemma zero_re : (0 : QuadExt p c₁ c₀).re = 0 := rfl
private lemma zero_im : (0 : QuadExt p c₁ c₀).im = 0 := rfl
private lemma one_re : (1 : QuadExt p c₁ c₀).re = 1 := rfl
private lemma one_im : (1 : QuadExt p c₁ c₀).im = 0 := rfl
private lemma add_re (z w : QuadExt p c₁ c₀) : (z + w).re = z.re + w.re := rfl
private lemma add_im (z w : QuadExt p c₁ c₀) : (z + w).im = z.im + w.im := rfl
private lemma neg_re (z : QuadExt p c₁ c₀) : (-z).re = -z.re := rfl
private lemma neg_im (z : QuadExt p c₁ c₀) : (-z).im = -z.im := rfl
private lemma mul_re (z w : QuadExt p c₁ c₀) : (z * w).re = z.re * w.re + c₀ * z.im * w.im := rfl
private lemma mul_im (z w : QuadExt p c₁ c₀) : (z * w).im = z.re * w.im + z.im * w.re + c₁ * z.im * w.im := rfl

private instance : CommRing (QuadExt p c₁ c₀) where
  add_assoc a b c := by ext <;> simp [add_re, add_im, add_assoc]
  zero_add a := by ext <;> simp [add_re, add_im, zero_re, zero_im]
  add_zero a := by ext <;> simp [add_re, add_im, zero_re, zero_im]
  add_comm a b := by ext <;> simp [add_re, add_im, add_comm]
  neg_add_cancel a := by ext <;> simp [add_re, add_im, neg_re, neg_im, zero_re, zero_im]
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := by ext <;> simp only [mul_re, mul_im] <;> ring
  one_mul a := by ext <;> simp only [mul_re, mul_im, one_re, one_im] <;> ring
  mul_one a := by ext <;> simp only [mul_re, mul_im, one_re, one_im] <;> ring
  left_distrib a b c := by ext <;> simp only [add_re, add_im, mul_re, mul_im] <;> ring
  right_distrib a b c := by ext <;> simp only [add_re, add_im, mul_re, mul_im] <;> ring
  zero_mul a := by ext <;> simp only [mul_re, mul_im, zero_re, zero_im] <;> ring
  mul_zero a := by ext <;> simp only [mul_re, mul_im, zero_re, zero_im] <;> ring
  mul_comm a b := by ext <;> simp only [mul_re, mul_im] <;> ring

private def gen : QuadExt p c₁ c₀ := ⟨0, 1⟩
private def norm (z : QuadExt p c₁ c₀) : ZMod p :=
  z.re ^ 2 + c₁ * z.re * z.im - c₀ * z.im ^ 2

private def ofZMod : ZMod p →+* QuadExt p c₁ c₀ where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp only [mul_re, mul_im] <;> ring
  map_zero' := rfl
  map_add' a b := by ext <;> simp [add_re, add_im]

private lemma norm_one : norm (1 : QuadExt p c₁ c₀) = 1 := by
  unfold norm; simp only [one_re, one_im]; ring

private lemma norm_zero : norm (0 : QuadExt p c₁ c₀) = 0 := by
  unfold norm; simp only [zero_re, zero_im]; ring

private lemma norm_mul (z w : QuadExt p c₁ c₀) : norm (z * w) = norm z * norm w := by
  unfold norm; simp only [mul_re, mul_im]; ring

private lemma norm_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → QuadExt p c₁ c₀) :
    norm (∏ x ∈ s, f x) = ∏ x ∈ s, norm (f x) := by
  induction s using Finset.induction_on with
  | empty => simp [norm_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, norm_mul, ih]

private lemma norm_gen_sub_ofZMod (a : ZMod p) :
    norm ((gen : QuadExt p c₁ c₀) - ofZMod a) = a ^ 2 - c₁ * a - c₀ := by
  rw [sub_eq_add_neg]; unfold norm
  change ((0 : ZMod p) + -a) ^ 2 + c₁ * (0 + -a) * (1 + -0) - c₀ * (1 + -0) ^ 2 = a ^ 2 - c₁ * a - c₀
  ring

private lemma gen_pow_two_gauss : (gen : QuadExt p 0 (-1)) ^ 2 = -1 := by
  rw [sq]; ext
  · change (0 : ZMod p) * 0 + (-1) * 1 * 1 = -(1 : ZMod p); ring
  · change (0 : ZMod p) * 1 + 1 * 0 + 0 * 1 * 1 = -(0 : ZMod p); ring

private lemma gen_pow_four_gauss : (gen : QuadExt p 0 (-1)) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, gen_pow_two_gauss]; ring

private lemma gen_pow_three_eisenstein : (gen : QuadExt p (-1) (-1)) ^ 3 = 1 := by
  rw [pow_succ, sq]; ext
  · change ((0 : ZMod p) * 0 + (-1) * 1 * 1) * 0 + (-1) * ((0 : ZMod p) * 1 + 1 * 0 + (-1) * 1 * 1) * 1 = 1
    ring
  · change ((0 : ZMod p) * 0 + (-1) * 1 * 1) * 1 + ((0 : ZMod p) * 1 + 1 * 0 + (-1) * 1 * 1) * 0 +
      (-1) * ((0 : ZMod p) * 1 + 1 * 0 + (-1) * 1 * 1) * 1 = 0
    ring

end QuadExt

/-! ### Section 2: Polynomial Identity `∏_{a ≠ 0} (X - C a) = X^(p - 1) - 1` Over `ZMod p` -/

private lemma poly_prod_nonzero_eq_X_pow_sub_one (p : ℕ) [Fact p.Prime] :
    (∏ a ∈ (Finset.univ : Finset (ZMod p)).erase 0, (Polynomial.X - Polynomial.C a)) =
      Polynomial.X ^ (p - 1) - 1 := by
  have hp : p.Prime := Fact.out
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  set S : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).erase 0
  have hS_card : S.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  have hmonP : (∏ a ∈ S, (Polynomial.X - Polynomial.C a)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a
  have hmonQ : (Polynomial.X ^ (p - 1) - (1 : Polynomial (ZMod p))).Monic := by
    rw [show (1 : Polynomial (ZMod p)) = Polynomial.C 1 from (map_one Polynomial.C).symm]
    exact Polynomial.monic_X_pow_sub_C 1 hp1.ne'
  have hcop : Set.Pairwise (S : Set (ZMod p))
      (fun a b => IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b)) := by
    intro a _ b _ hab
    have hba : (b - a : ZMod p) ≠ 0 := sub_ne_zero.mpr hab.symm
    refine ⟨Polynomial.C (b - a)⁻¹, -Polynomial.C (b - a)⁻¹, ?_⟩
    have hlin : Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
        -Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C b) =
        Polynomial.C ((b - a)⁻¹ * (b - a)) := by
      rw [map_mul, map_sub]; ring
    rw [hlin, inv_mul_cancel₀ hba, map_one]
  have hdvd : (∏ a ∈ S, (Polynomial.X - Polynomial.C a)) ∣ (Polynomial.X ^ (p - 1) - 1) := by
    refine Finset.prod_dvd_of_coprime hcop fun a ha => ?_
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    simp [ZMod.pow_card_sub_one_eq_one ha0]
  have hdegP : (∏ a ∈ S, (Polynomial.X - Polynomial.C a)).natDegree = p - 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a]
    simp [hS_card]
  have hdegQ : (Polynomial.X ^ (p - 1) - (1 : Polynomial (ZMod p))).natDegree = p - 1 := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow (p - 1)
    · rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; exact hp1
  obtain ⟨r, hr⟩ := hdvd
  have hr_ne : r ≠ 0 := by
    intro hr0; rw [hr0, mul_zero] at hr
    have h1 := hmonQ.ne_zero; exact h1 hr
  have hdeg_mul : (∏ a ∈ S, (Polynomial.X - Polynomial.C a)).natDegree + r.natDegree = p - 1 := by
    rw [← hdegQ, hr, Polynomial.natDegree_mul hmonP.ne_zero hr_ne]
  have hr_deg0 : r.natDegree = 0 := by linarith
  have hr_lc : r.leadingCoeff = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hr
    rw [Polynomial.leadingCoeff_mul, hmonP.leadingCoeff, hmonQ.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hr_one : r = 1 := by
    have hrc : r.coeff 0 = 1 := by simpa [Polynomial.leadingCoeff, hr_deg0] using hr_lc
    rw [Polynomial.eq_C_of_natDegree_eq_zero hr_deg0, hrc, map_one]
  rw [hr, hr_one, mul_one]

private lemma prod_Icc_norm_eq_eval_quadExt {p : ℕ} [Fact p.Prime] (c₁ c₀ : ZMod p) :
    (∏ j ∈ Finset.Icc 1 (p - 1), ((j : ZMod p) ^ 2 - c₁ * (j : ZMod p) - c₀)) =
      QuadExt.norm ((QuadExt.gen : QuadExt p c₁ c₀) ^ (p - 1) - 1) := by
  have hp : p.Prime := Fact.out
  set S : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).erase 0
  set ev : Polynomial (ZMod p) →+* QuadExt p c₁ c₀ :=
    Polynomial.eval₂RingHom QuadExt.ofZMod QuadExt.gen
  have hev := congrArg ev (poly_prod_nonzero_eq_X_pow_sub_one p)
  rw [map_prod, map_sub, map_pow, map_one] at hev
  have hev' : (∏ a ∈ S, ((QuadExt.gen : QuadExt p c₁ c₀) - QuadExt.ofZMod a)) =
      QuadExt.gen ^ (p - 1) - 1 := by
    simpa [ev] using hev
  have hnorm := congrArg QuadExt.norm hev'
  rw [QuadExt.norm_prod] at hnorm
  rw [← hnorm]
  refine Finset.prod_bij (fun j _ => (j : ZMod p)) ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    have hlt : j < p := Nat.lt_of_le_of_lt h2 (Nat.sub_lt hp.pos Nat.zero_lt_one)
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h0
    have hdvd : p ∣ j := (ZMod.natCast_eq_zero_iff j p).mp h0
    have hle : p ≤ j := Nat.le_of_dvd (Nat.lt_of_lt_of_le Nat.zero_lt_one h1) hdvd
    linarith
  · intro j₁ hj₁ j₂ hj₂ hEq
    have hlt₁ : j₁ < p := Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hj₁).2 (Nat.sub_lt hp.pos Nat.zero_lt_one)
    have hlt₂ : j₂ < p := Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hj₂).2 (Nat.sub_lt hp.pos Nat.zero_lt_one)
    have hv := congrArg ZMod.val hEq
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
    exact hv
  · intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    have hval_pos : 0 < a.val := Nat.pos_of_ne_zero fun hv => ha0 (by rw [← ZMod.natCast_zmod_val a, hv, Nat.cast_zero])
    have hval_le : a.val ≤ p - 1 := Nat.le_sub_one_of_lt (ZMod.val_lt a)
    exact ⟨a.val, Finset.mem_Icc.mpr ⟨hval_pos, hval_le⟩, ZMod.natCast_zmod_val a⟩
  · intro j _
    exact (QuadExt.norm_gen_sub_ofZMod (j : ZMod p)).symm

/-! ### Section 3: Exact Mod-`p` Residue Fingerprints for `A_{p-1}` and `B_{p-1}` -/

private lemma nat_cast_eq_of_mod_eq {p a b : ℕ} [Fact p.Prime] (hb : b < p)
    (h : (a : ZMod p) = (b : ZMod p)) : a % p = b := by
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hb] at hv
  exact hv

/-- **Gaussian Full-Product Residue (`A_{p-1} mod p`):**
For every prime `p > 3`, `A_{p-1} % p = 0` when `p % 4 = 1`, and `A_{p-1} % p = 4` when `p % 4 = 3`. -/
theorem gaussianGammaProd_mod_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    gaussianGammaProd (p - 1) % p = if p % 4 = 1 then 0 else 4 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp4_lt : 4 < p :=
    lt_of_le_of_ne hp3 fun h4 => (by norm_num : ¬ Nat.Prime 4) (h4 ▸ hp)
  have hcast : (gaussianGammaProd (p - 1) : ZMod p) =
      QuadExt.norm ((QuadExt.gen : QuadExt p 0 (-1)) ^ (p - 1) - 1) := by
    unfold gaussianGammaProd
    rw [Nat.cast_prod, ← prod_Icc_norm_eq_eval_quadExt (p := p) (0 : ZMod p) (-1 : ZMod p)]
    refine Finset.prod_congr rfl fun j _ => ?_
    push_cast; ring
  have hp_odd : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
    · exfalso
      have h2p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h0)
      linarith
    · exact h1
  have h24 : p % 4 % 2 = p % 2 := Nat.mod_mod_of_dvd p (by norm_num)
  have hlt4 : p % 4 < 4 := Nat.mod_lt p (by norm_num)
  interval_cases h4 : p % 4
  · simp_all
  · simp only [↓reduceIte]
    obtain ⟨k, hk⟩ : ∃ k, p = 4 * k + 1 := ⟨p / 4, by have := Nat.div_add_mod p 4; linarith⟩
    have hsub : p - 1 = 4 * k := Nat.sub_eq_of_eq_add (by linarith)
    have hrhs : (QuadExt.gen : QuadExt p 0 (-1)) ^ (p - 1) - 1 = 0 := by
      rw [hsub, pow_mul, QuadExt.gen_pow_four_gauss, one_pow, sub_self]
    rw [hrhs, QuadExt.norm_zero] at hcast
    exact nat_cast_eq_of_mod_eq hp.pos (by simpa using hcast)
  · simp_all
  · simp only [show (3 : ℕ) ≠ 1 by norm_num, ↓reduceIte]
    obtain ⟨k, hk⟩ : ∃ k, p = 4 * k + 3 := ⟨p / 4, by have := Nat.div_add_mod p 4; linarith⟩
    have hsub : p - 1 = 4 * k + 2 := Nat.sub_eq_of_eq_add (by linarith)
    have hrhs : (QuadExt.gen : QuadExt p 0 (-1)) ^ (p - 1) - 1 = (-1 : QuadExt p 0 (-1)) - 1 := by
      rw [hsub, pow_add, pow_mul, QuadExt.gen_pow_four_gauss, one_pow, one_mul,
        QuadExt.gen_pow_two_gauss]
    rw [hrhs] at hcast
    have h4z : (gaussianGammaProd (p - 1) : ZMod p) = ((4 : ℕ) : ZMod p) := by
      rw [hcast, sub_eq_add_neg]; unfold QuadExt.norm
      change (-(1 : ZMod p) + -(1 : ZMod p)) ^ 2 +
          0 * (-(1 : ZMod p) + -(1 : ZMod p)) * (-(0 : ZMod p) + -(0 : ZMod p)) -
          (-1 : ZMod p) * (-(0 : ZMod p) + -(0 : ZMod p)) ^ 2 = ((4 : ℕ) : ZMod p)
      push_cast; ring
    exact nat_cast_eq_of_mod_eq hp4_lt h4z

/-- **Eisenstein Full-Product Residue (`B_{p-1} mod p`):**
For every prime `p > 3`, `B_{p-1} % p = 0` when `p % 3 = 1`, and `B_{p-1} % p = 3` when `p % 3 = 2`. -/
theorem eisensteinGammaProd_mod_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    eisensteinGammaProd (p - 1) % p = if p % 3 = 1 then 0 else 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hcast : (eisensteinGammaProd (p - 1) : ZMod p) =
      QuadExt.norm ((QuadExt.gen : QuadExt p (-1) (-1)) ^ (p - 1) - 1) := by
    unfold eisensteinGammaProd
    rw [Nat.cast_prod, ← prod_Icc_norm_eq_eval_quadExt (p := p) (-1 : ZMod p) (-1 : ZMod p)]
    refine Finset.prod_congr rfl fun j _ => ?_
    push_cast; ring
  have hlt3 : p % 3 < 3 := Nat.mod_lt p (by norm_num)
  interval_cases h3 : p % 3
  · exfalso
    have h3p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h3)
    linarith
  · simp only [↓reduceIte]
    obtain ⟨k, hk⟩ : ∃ k, p = 3 * k + 1 := ⟨p / 3, by have := Nat.div_add_mod p 3; linarith⟩
    have hsub : p - 1 = 3 * k := Nat.sub_eq_of_eq_add (by linarith)
    have hrhs : (QuadExt.gen : QuadExt p (-1) (-1)) ^ (p - 1) - 1 = 0 := by
      rw [hsub, pow_mul, QuadExt.gen_pow_three_eisenstein, one_pow, sub_self]
    rw [hrhs, QuadExt.norm_zero] at hcast
    exact nat_cast_eq_of_mod_eq hp.pos (by simpa using hcast)
  · simp only [show (2 : ℕ) ≠ 1 by norm_num, ↓reduceIte]
    obtain ⟨k, hk⟩ : ∃ k, p = 3 * k + 2 := ⟨p / 3, by have := Nat.div_add_mod p 3; linarith⟩
    have hsub : p - 1 = 3 * k + 1 := Nat.sub_eq_of_eq_add (by linarith)
    have hrhs : (QuadExt.gen : QuadExt p (-1) (-1)) ^ (p - 1) - 1 =
        (QuadExt.gen : QuadExt p (-1) (-1)) - 1 := by
      rw [hsub, pow_add, pow_mul, QuadExt.gen_pow_three_eisenstein, one_pow, one_mul, pow_one]
    rw [hrhs] at hcast
    have h3z : (eisensteinGammaProd (p - 1) : ZMod p) = ((3 : ℕ) : ZMod p) := by
      rw [hcast, sub_eq_add_neg]; unfold QuadExt.norm
      change ((0 : ZMod p) + -(1 : ZMod p)) ^ 2 +
          (-1 : ZMod p) * ((0 : ZMod p) + -(1 : ZMod p)) * ((1 : ZMod p) + -(0 : ZMod p)) -
          (-1 : ZMod p) * ((1 : ZMod p) + -(0 : ZMod p)) ^ 2 = ((3 : ℕ) : ZMod p)
      push_cast; ring
    exact nat_cast_eq_of_mod_eq hp3 h3z

/-- **Four-Rail Exact Shifted-Gamma Fingerprint (`#030` Bridge):**
For every prime `p > 3`, the residue pair `(A_{p-1} % p, B_{p-1} % p)` uniquely classifies the
mod-12 prime rail: `R1 ↔ (0, 0)`, `R5 ↔ (0, 3)`, `R7 ↔ (4, 0)`, `R11 ↔ (4, 3)`. -/
theorem shiftedGamma_fourRail_fingerprint {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    (p % 12 = 1 → gaussianGammaProd (p - 1) % p = 0 ∧ eisensteinGammaProd (p - 1) % p = 0) ∧
    (p % 12 = 5 → gaussianGammaProd (p - 1) % p = 0 ∧ eisensteinGammaProd (p - 1) % p = 3) ∧
    (p % 12 = 7 → gaussianGammaProd (p - 1) % p = 4 ∧ eisensteinGammaProd (p - 1) % p = 0) ∧
    (p % 12 = 11 → gaussianGammaProd (p - 1) % p = 4 ∧ eisensteinGammaProd (p - 1) % p = 3) := by
  have hA := gaussianGammaProd_mod_prime hp hp3
  have hB := eisensteinGammaProd_mod_prime hp hp3
  have h4 : p % 12 % 4 = p % 4 := Nat.mod_mod_of_dvd p (by norm_num)
  have h3 : p % 12 % 3 = p % 3 := Nat.mod_mod_of_dvd p (by norm_num)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h] at h4 h3; norm_num at h4 h3; simp [hA, hB, ← h4, ← h3]
  · rw [h] at h4 h3; norm_num at h4 h3; simp [hA, hB, ← h4, ← h3]
  · rw [h] at h4 h3; norm_num at h4 h3; simp [hA, hB, ← h4, ← h3]
  · rw [h] at h4 h3; norm_num at h4 h3; simp [hA, hB, ← h4, ← h3]

/-! ### Section 4: Half-Cutoff Divisibility (`M ≥ p / 2`) & Inert-Prime Permanence -/

private lemma prime_dvd_finset_prod {ι : Type*} [DecidableEq ι] {p : ℕ} (hp : p.Prime)
    {s : Finset ι} {f : ι → ℕ} (h : p ∣ ∏ x ∈ s, f x) : ∃ x ∈ s, p ∣ f x := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at h
    exact False.elim (hp.not_dvd_one h)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with hfa | hfs
    · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
    · obtain ⟨x, hxs, hfx⟩ := ih hfs
      exact ⟨x, Finset.mem_insert_of_mem hxs, hfx⟩

theorem prime_not_dvd_gaussianGammaProd_of_mod4_ne_one {p M : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (h4 : p % 4 ≠ 1) : ¬ p ∣ gaussianGammaProd M := by
  intro hdvd
  obtain ⟨j, _, hj⟩ := prime_dvd_finset_prod hp hdvd
  set r := j % p
  have hr_dvd : p ∣ r ^ 2 + 1 := by
    have hmod : (r ^ 2 + 1) % p = (j ^ 2 + 1) % p := by
      dsimp only [r]; rw [Nat.add_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.add_mod]
    exact Nat.dvd_of_mod_eq_zero (by rw [hmod, Nat.mod_eq_zero_of_dvd hj])
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by linarith
    rw [hr0] at hr_dvd
    have hle := Nat.le_of_dvd (by norm_num) hr_dvd
    linarith
  have hr_le : r ≤ p - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt j hp.pos)
  have hfull : p ∣ gaussianGammaProd (p - 1) :=
    dvd_trans hr_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩))
  have hmod := gaussianGammaProd_mod_prime hp hp3
  rw [Nat.mod_eq_zero_of_dvd hfull] at hmod
  simp [h4] at hmod

theorem prime_not_dvd_eisensteinGammaProd_of_mod3_ne_one {p M : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (h3 : p % 3 ≠ 1) : ¬ p ∣ eisensteinGammaProd M := by
  intro hdvd
  obtain ⟨j, _, hj⟩ := prime_dvd_finset_prod hp hdvd
  set r := j % p
  have hr_dvd : p ∣ r ^ 2 + r + 1 := by
    have hmod : (r ^ 2 + r + 1) % p = (j ^ 2 + j + 1) % p := by
      dsimp only [r]; simp only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod]
    exact Nat.dvd_of_mod_eq_zero (by rw [hmod, Nat.mod_eq_zero_of_dvd hj])
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by linarith
    rw [hr0] at hr_dvd
    have hle := Nat.le_of_dvd (by norm_num) hr_dvd
    linarith
  have hr_le : r ≤ p - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt j hp.pos)
  have hfull : p ∣ eisensteinGammaProd (p - 1) :=
    dvd_trans hr_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩))
  have hmod := eisensteinGammaProd_mod_prime hp hp3
  rw [Nat.mod_eq_zero_of_dvd hfull] at hmod
  simp [h3] at hmod

/-- **Gaussian Half-Cutoff Splitting:** for every prime `p > 3` and every `M ≥ p / 2`,
`p ∣ gaussianGammaProd M ↔ p % 4 = 1`. -/
theorem prime_dvd_gaussianGammaProd_iff {p M : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hM : p / 2 ≤ M) :
    p ∣ gaussianGammaProd M ↔ p % 4 = 1 := by
  constructor
  · intro hdvd
    by_contra h4
    exact prime_not_dvd_gaussianGammaProd_of_mod4_ne_one hp hp3 h4 hdvd
  · intro h4
    have hfull : p ∣ gaussianGammaProd (p - 1) := by
      apply Nat.dvd_of_mod_eq_zero
      rw [gaussianGammaProd_mod_prime hp hp3]; simp [h4]
    obtain ⟨j, hj_mem, hj_dvd⟩ := prime_dvd_finset_prod hp hfull
    obtain ⟨hj1, hjp⟩ := Finset.mem_Icc.mp hj_mem
    have hjp_lt : j < p := Nat.lt_of_le_of_lt hjp (Nat.sub_lt hp.pos Nat.zero_lt_one)
    rcases le_or_gt j (p / 2) with hle | hgt
    · exact dvd_trans hj_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hj1, hle.trans hM⟩))
    · set j' := p - j
      have hj'1 : 1 ≤ j' := Nat.le_sub_of_add_le (by linarith)
      have hj'le : j' ≤ p / 2 := by
        have hdm := Nat.div_add_mod p 2
        have hmod2 : p % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt p (by norm_num))
        have hsub := Nat.sub_add_cancel (le_of_lt hjp_lt)
        dsimp only [j']; linarith
      have hj'_dvd : p ∣ j' ^ 2 + 1 := by
        have hid : (j' ^ 2 + 1 : ℤ) = (j ^ 2 + 1 : ℤ) + (p : ℤ) * ((p : ℤ) - 2 * (j : ℤ)) := by
          have : (j' : ℤ) = (p : ℤ) - (j : ℤ) := Int.ofNat_sub (le_of_lt hjp_lt)
          rw [this]; ring
        have hzdvd : (p : ℤ) ∣ (j' ^ 2 + 1 : ℤ) := by
          rw [hid]
          exact dvd_add (Int.natCast_dvd_natCast.mpr hj_dvd) (dvd_mul_right _ _)
        exact Int.natCast_dvd_natCast.mp (by exact_mod_cast hzdvd)
      exact dvd_trans hj'_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hj'1, hj'le.trans hM⟩))

/-- **Eisenstein Half-Cutoff Splitting:** for every prime `p > 3` and every `M ≥ p / 2`,
`p ∣ eisensteinGammaProd M ↔ p % 3 = 1`. -/
theorem prime_dvd_eisensteinGammaProd_iff {p M : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hM : p / 2 ≤ M) :
    p ∣ eisensteinGammaProd M ↔ p % 3 = 1 := by
  constructor
  · intro hdvd
    by_contra h3
    exact prime_not_dvd_eisensteinGammaProd_of_mod3_ne_one hp hp3 h3 hdvd
  · intro h3
    have hfull : p ∣ eisensteinGammaProd (p - 1) := by
      apply Nat.dvd_of_mod_eq_zero
      rw [eisensteinGammaProd_mod_prime hp hp3]; simp [h3]
    obtain ⟨j, hj_mem, hj_dvd⟩ := prime_dvd_finset_prod hp hfull
    obtain ⟨hj1, hjp⟩ := Finset.mem_Icc.mp hj_mem
    have hj_ne_pm1 : j ≠ p - 1 := by
      intro heq
      have hid : (j ^ 2 + j + 1 : ℤ) = (p : ℤ) * ((p : ℤ) - 1) + 1 := by
        have : (j : ℤ) = (p : ℤ) - 1 := by rw [heq]; exact Int.ofNat_sub hp.one_le
        rw [this]; ring
      have h1 : (p : ℤ) ∣ 1 := by
        have hd : (p : ℤ) ∣ (p : ℤ) * ((p : ℤ) - 1) + 1 := by
          rw [← hid]; exact_mod_cast hj_dvd
        exact (dvd_add_right (dvd_mul_right (p : ℤ) _)).mp hd
      have h1n : p ∣ 1 := Int.natCast_dvd_natCast.mp h1
      have hle := Nat.le_of_dvd (by norm_num) h1n
      linarith
    have hj_le_pm2 : j ≤ p - 2 := by
      have hlt : j < p - 1 := lt_of_le_of_ne hjp hj_ne_pm1
      have hsub1 := Nat.sub_add_cancel hp.one_le
      exact Nat.le_sub_of_add_le (by linarith)
    rcases le_or_gt j (p / 2) with hle | hgt
    · exact dvd_trans hj_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hj1, hle.trans hM⟩))
    · set j' := p - 1 - j
      have hj'1 : 1 ≤ j' := by
        have hlt : j < p - 1 := lt_of_le_of_ne hjp hj_ne_pm1
        dsimp only [j']
        exact Nat.le_sub_of_add_le (by linarith)
      have hj'le : j' ≤ p / 2 := by
        have hdm := Nat.div_add_mod p 2
        have hmod2 : p % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt p (by norm_num))
        dsimp only [j']
        have hsub1 := Nat.sub_add_cancel hjp
        have hsub2 := Nat.sub_add_cancel hp.one_le
        linarith
      have hj'_dvd : p ∣ j' ^ 2 + j' + 1 := by
        have hid : (j' ^ 2 + j' + 1 : ℤ) =
            (j ^ 2 + j + 1 : ℤ) + (p : ℤ) * ((p : ℤ) - 2 * (j : ℤ) - 1) := by
          have : (j' : ℤ) = (p : ℤ) - 1 - (j : ℤ) := by
            dsimp only [j']; rw [Int.ofNat_sub hjp, Int.ofNat_sub hp.one_le]; push_cast; ring
          rw [this]; ring
        have hzdvd : (p : ℤ) ∣ (j' ^ 2 + j' + 1 : ℤ) := by
          rw [hid]
          exact dvd_add (Int.natCast_dvd_natCast.mpr hj_dvd) (dvd_mul_right _ _)
        exact Int.natCast_dvd_natCast.mp (by exact_mod_cast hzdvd)
      exact dvd_trans hj'_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hj'1, hj'le.trans hM⟩))

/-! ### Section 5: Simultaneous Half-Cutoff Primorial 4-Rail Partition -/

private lemma coprime_prime_prod_of_not_mem {S : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hS : ∀ q ∈ S, q.Prime) (hpS : p ∉ S) : Nat.Coprime p (∏ q ∈ S, q) := by
  refine Nat.Coprime.prod_right fun q hq => ?_
  have hne : p ≠ q := fun heq => hpS (heq ▸ hq)
  exact (Nat.coprime_primes hp (hS q hq)).mpr hne

private lemma gcd_prod_primes_eq_prod_filter {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (X : ℕ) :
    Nat.gcd (∏ p ∈ S, p) X = ∏ p ∈ S.filter (fun p => p ∣ X), p := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := coprime_prime_prod_of_not_mem hp hs hps
    rw [Finset.prod_insert hps, Finset.filter_insert]
    have hmul : Nat.gcd (p * ∏ q ∈ s, q) X = Nat.gcd p X * Nat.gcd (∏ q ∈ s, q) X := by
      rw [Nat.gcd_comm, hcop.gcd_mul X, Nat.gcd_comm X p, Nat.gcd_comm X]
    rw [hmul, ih hs]
    by_cases hpx : p ∣ X
    · simp [hpx, Finset.prod_insert, hps, Nat.gcd_eq_left hpx]
    · simp [hpx, (hp.coprime_iff_not_dvd.mpr hpx).gcd_eq_one]

private lemma coprime_prod_disjoint_primes {A B : Finset ℕ}
    (hA : ∀ p ∈ A, p.Prime) (hB : ∀ q ∈ B, q.Prime) (hdisj : Disjoint A B) :
    Nat.Coprime (∏ p ∈ A, p) (∏ q ∈ B, q) := by
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
  have hne : p ≠ q := fun heq => Finset.disjoint_left.mp hdisj hp (heq ▸ hq)
  exact (Nat.coprime_primes (hA p hp) (hB q hq)).mpr hne

private lemma prime_gt_three_mod12_cases {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
  have hlt : p % 12 < 12 := Nat.mod_lt p (by norm_num)
  have hnot2 : p % 2 ≠ 0 := fun h0 => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h0); linarith
  have hnot3 : p % 3 ≠ 0 := fun h0 => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0); linarith
  have h2 : p % 12 % 2 = p % 2 := Nat.mod_mod_of_dvd p (by norm_num)
  have h3 : p % 12 % 3 = p % 3 := Nat.mod_mod_of_dvd p (by norm_num)
  interval_cases h12 : p % 12 <;> simp_all

/-- **Simultaneous Half-Cutoff Primorial 4-Rail Partition (`W = W₁ W₅ W₇ W₁₁`):**
For any finite prime bank `S` with `3 < p ≤ L` for all `p ∈ S`, setting `W = ∏ p ∈ S, p`,
`M = L / 2`, `G = gcd(W, A_M)`, `E = gcd(W, B_M)`, `C = gcd(G, E)` recovers all four disjoint
mod-12 rail products simultaneously with exact factorization `W₁ * W₅ * W₇ * W₁₁ = W`. -/
theorem shiftedGamma_primorial_fourRail_partition {S : Finset ℕ} {L : ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ p ≤ L) :
    let W := ∏ p ∈ S, p
    let M := L / 2
    let G := Nat.gcd W (gaussianGammaProd M)
    let E := Nat.gcd W (eisensteinGammaProd M)
    let C := Nat.gcd G E
    let W1 := ∏ p ∈ S.filter (fun p => p % 12 = 1), p
    let W5 := ∏ p ∈ S.filter (fun p => p % 12 = 5), p
    let W7 := ∏ p ∈ S.filter (fun p => p % 12 = 7), p
    let W11 := ∏ p ∈ S.filter (fun p => p % 12 = 11), p
    C = W1 ∧ G / C = W5 ∧ E / C = W7 ∧ W / Nat.lcm G E = W11 ∧
    W1 * W5 * W7 * W11 = W ∧
    Nat.Coprime W1 W5 ∧ Nat.Coprime W1 W7 ∧ Nat.Coprime W1 W11 ∧
    Nat.Coprime W5 W7 ∧ Nat.Coprime W5 W11 ∧ Nat.Coprime W7 W11 := by
  intro W M G E C W1 W5 W7 W11
  have hSpr : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  have hG_fil : G = ∏ p ∈ S.filter (fun p => p % 12 = 1 ∨ p % 12 = 5), p := by
    dsimp only [G, W]
    rw [gcd_prod_primes_eq_prod_filter hSpr]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext p; simp only [Finset.mem_filter]
    refine and_congr_right fun hpS => ?_
    obtain ⟨hp, hp3, hpL⟩ := hS p hpS
    have hM : p / 2 ≤ M := Nat.div_le_div_right hpL
    rw [prime_dvd_gaussianGammaProd_iff hp hp3 hM]
    have h4 : p % 12 % 4 = p % 4 := Nat.mod_mod_of_dvd p (by norm_num)
    rcases prime_gt_three_mod12_cases hp hp3 with h | h | h | h <;> (rw [h] at h4; norm_num at h4; simp [h, ← h4])
  have hE_fil : E = ∏ p ∈ S.filter (fun p => p % 12 = 1 ∨ p % 12 = 7), p := by
    dsimp only [E, W]
    rw [gcd_prod_primes_eq_prod_filter hSpr]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext p; simp only [Finset.mem_filter]
    refine and_congr_right fun hpS => ?_
    obtain ⟨hp, hp3, hpL⟩ := hS p hpS
    have hM : p / 2 ≤ M := Nat.div_le_div_right hpL
    rw [prime_dvd_eisensteinGammaProd_iff hp hp3 hM]
    have h3 : p % 12 % 3 = p % 3 := Nat.mod_mod_of_dvd p (by norm_num)
    rcases prime_gt_three_mod12_cases hp hp3 with h | h | h | h <;> (rw [h] at h3; norm_num at h3; simp [h, ← h3])
  set S1 := S.filter (fun p => p % 12 = 1)
  set S5 := S.filter (fun p => p % 12 = 5)
  set S7 := S.filter (fun p => p % 12 = 7)
  set S11 := S.filter (fun p => p % 12 = 11)
  have hd15 : Disjoint S1 S5 := Finset.disjoint_filter.mpr fun _ _ h1 h5 => by linarith
  have hd17 : Disjoint S1 S7 := Finset.disjoint_filter.mpr fun _ _ h1 h7 => by linarith
  have hd111 : Disjoint S1 S11 := Finset.disjoint_filter.mpr fun _ _ h1 h11 => by linarith
  have hd57 : Disjoint S5 S7 := Finset.disjoint_filter.mpr fun _ _ h5 h7 => by linarith
  have hd511 : Disjoint S5 S11 := Finset.disjoint_filter.mpr fun _ _ h5 h11 => by linarith
  have hd711 : Disjoint S7 S11 := Finset.disjoint_filter.mpr fun _ _ h7 h11 => by linarith
  have hG_eq : G = W1 * W5 := by
    rw [hG_fil, show S.filter (fun p => p % 12 = 1 ∨ p % 12 = 5) = S1 ∪ S5 by
      ext p; simp [S1, S5, and_or_left], Finset.prod_union hd15]
  have hE_eq : E = W1 * W7 := by
    rw [hE_fil, show S.filter (fun p => p % 12 = 1 ∨ p % 12 = 7) = S1 ∪ S7 by
      ext p; simp [S1, S7, and_or_left], Finset.prod_union hd17]
  have hS_union : S = S1 ∪ S5 ∪ S7 ∪ S11 := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, S1, S5, S7, S11]
    constructor
    · intro hpS
      rcases prime_gt_three_mod12_cases (hS p hpS).1 (hS p hpS).2.1 with h | h | h | h <;> simp [hpS, h]
    · rintro (((h | h) | h) | h) <;> exact h.1
  have hW_eq : W1 * W5 * W7 * W11 = W := by
    have hd15_7 : Disjoint (S1 ∪ S5) S7 := Finset.disjoint_union_left.mpr ⟨hd17, hd57⟩
    have hd157_11 : Disjoint (S1 ∪ S5 ∪ S7) S11 :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd111, hd511⟩, hd711⟩
    dsimp only [W, W1, W5, W7, W11]
    conv_rhs => rw [hS_union]
    rw [Finset.prod_union hd157_11, Finset.prod_union hd15_7, Finset.prod_union hd15]
  have hpr : ∀ r, ∀ p ∈ S.filter (fun q => q % 12 = r), p.Prime :=
    fun _ p hp => hSpr p (Finset.mem_filter.mp hp).1
  have hcop15 : Nat.Coprime W1 W5 := coprime_prod_disjoint_primes (hpr 1) (hpr 5) hd15
  have hcop17 : Nat.Coprime W1 W7 := coprime_prod_disjoint_primes (hpr 1) (hpr 7) hd17
  have hcop111 : Nat.Coprime W1 W11 := coprime_prod_disjoint_primes (hpr 1) (hpr 11) hd111
  have hcop57 : Nat.Coprime W5 W7 := coprime_prod_disjoint_primes (hpr 5) (hpr 7) hd57
  have hcop511 : Nat.Coprime W5 W11 := coprime_prod_disjoint_primes (hpr 5) (hpr 11) hd511
  have hcop711 : Nat.Coprime W7 W11 := coprime_prod_disjoint_primes (hpr 7) (hpr 11) hd711
  have hW1_pos : 0 < W1 := Finset.prod_pos fun p hp => (hpr 1 p hp).pos
  have hW5_pos : 0 < W5 := Finset.prod_pos fun p hp => (hpr 5 p hp).pos
  have hW7_pos : 0 < W7 := Finset.prod_pos fun p hp => (hpr 7 p hp).pos
  have hC_eq : C = W1 := by
    dsimp only [C]
    rw [hG_eq, hE_eq, Nat.gcd_mul_left, hcop57.gcd_eq_one, mul_one]
  have hGC : G / C = W5 := by rw [hG_eq, hC_eq, Nat.mul_div_cancel_left _ hW1_pos]
  have hEC : E / C = W7 := by rw [hE_eq, hC_eq, Nat.mul_div_cancel_left _ hW1_pos]
  have hlcm : Nat.lcm G E = W1 * W5 * W7 := by
    have hgl := Nat.gcd_mul_lcm G E
    have hC_pos : 0 < C := hC_eq ▸ hW1_pos
    have hmul : C * Nat.lcm G E = C * (W1 * W5 * W7) := by
      calc C * Nat.lcm G E = G * E := hgl
        _ = (W1 * W5) * (W1 * W7) := by rw [hG_eq, hE_eq]
        _ = W1 * (W1 * W5 * W7) := by ring
        _ = C * (W1 * W5 * W7) := by rw [hC_eq]
    exact Nat.eq_of_mul_eq_mul_left hC_pos hmul
  have hW11_eq : W / Nat.lcm G E = W11 := by
    rw [← hW_eq, hlcm, Nat.mul_div_cancel_left _ (by positivity)]
  exact ⟨hC_eq, hGC, hEC, hW11_eq, hW_eq, hcop15, hcop17, hcop111, hcop57, hcop511, hcop711⟩

/-! ### Section 6: `R11` Double-Inertness & `P-2` Forced Double-Splitting Law -/

/-- **Double-Inertness of `R11` Primes:** every prime `p ≡ 11 (mod 12)` stays coprime to both
`A_M` and `B_M` for every cutoff `M : ℕ`. -/
theorem r11_prime_coprime_gammaProds {p : ℕ} (hp : p.Prime) (h11 : p % 12 = 11) (M : ℕ) :
    Nat.Coprime p (gaussianGammaProd M) ∧ Nat.Coprime p (eisensteinGammaProd M) := by
  have hp3 : 3 < p := by
    by_contra hle
    have hlt : p < 12 := by linarith
    rw [Nat.mod_eq_of_lt hlt] at h11
    linarith
  have h4 : p % 4 ≠ 1 := by
    have h := Nat.mod_mod_of_dvd p (show 4 ∣ 12 by norm_num)
    rw [h11] at h; norm_num at h; linarith
  have h3 : p % 3 ≠ 1 := by
    have h := Nat.mod_mod_of_dvd p (show 3 ∣ 12 by norm_num)
    rw [h11] at h; norm_num at h; linarith
  exact ⟨hp.coprime_iff_not_dvd.mpr (prime_not_dvd_gaussianGammaProd_of_mod4_ne_one hp hp3 h4),
    hp.coprime_iff_not_dvd.mpr (prime_not_dvd_eisensteinGammaProd_of_mod3_ne_one hp hp3 h3)⟩

/-- **`R11` `P-2` Forced Double-Splitting Law:**
No `P-2` semiprime `p * q` (`p, q > 3` prime) on rail `R11` can have both factors in `R11`;
it MUST lie in `(R1, R11)` or `(R5, R7)` and therefore MUST have nontrivial common factors with
**both** `A_{max(p,q)/2}` **and** `B_{max(p,q)/2}` (unlike every `R11` prime, which stays coprime
to both forever). -/
theorem r11_semiprime_forced_gamma_split {p q : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hq : q.Prime) (hq3 : 3 < q) (h11 : (p * q) % 12 = 11) :
    ((p % 12 = 1 ∧ q % 12 = 11) ∨ (p % 12 = 11 ∧ q % 12 = 1) ∨
     (p % 12 = 5 ∧ q % 12 = 7) ∨ (p % 12 = 7 ∧ q % 12 = 5)) ∧
    ¬ Nat.Coprime (p * q) (gaussianGammaProd (max p q / 2)) ∧
    ¬ Nat.Coprime (p * q) (eisensteinGammaProd (max p q / 2)) := by
  have hpair : (p % 12 = 1 ∧ q % 12 = 11) ∨ (p % 12 = 11 ∧ q % 12 = 1) ∨
      (p % 12 = 5 ∧ q % 12 = 7) ∨ (p % 12 = 7 ∧ q % 12 = 5) := by
    rw [Nat.mul_mod] at h11
    rcases prime_gt_three_mod12_cases hp hp3 with hp12 | hp12 | hp12 | hp12 <;>
      rcases prime_gt_three_mod12_cases hq hq3 with hq12 | hq12 | hq12 | hq12 <;>
      simp_all
  have hMp : p / 2 ≤ max p q / 2 := Nat.div_le_div_right (le_max_left p q)
  have hMq : q / 2 ≤ max p q / 2 := Nat.div_le_div_right (le_max_right p q)
  have h4of12 : ∀ n : ℕ, n % 12 = 1 ∨ n % 12 = 5 → n % 4 = 1 := by
    intro n hn
    have h := Nat.mod_mod_of_dvd n (show 4 ∣ 12 by norm_num)
    rcases hn with hm | hm <;> (rw [hm] at h; norm_num at h; exact h.symm)
  have h3of12 : ∀ n : ℕ, n % 12 = 1 ∨ n % 12 = 7 → n % 3 = 1 := by
    intro n hn
    have h := Nat.mod_mod_of_dvd n (show 3 ∣ 12 by norm_num)
    rcases hn with hm | hm <;> (rw [hm] at h; norm_num at h; exact h.symm)
  refine ⟨hpair, ?_, ?_⟩
  · intro hcopA
    rcases hpair with ⟨hp1, _⟩ | ⟨_, hq1⟩ | ⟨hp5, _⟩ | ⟨_, hq5⟩
    · have hdvd := (prime_dvd_gaussianGammaProd_iff hp hp3 hMp).mpr (h4of12 p (Or.inl hp1))
      exact hp.not_dvd_one ((Nat.coprime_mul_iff_left.mp hcopA).1.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hdvd)
    · have hdvd := (prime_dvd_gaussianGammaProd_iff hq hq3 hMq).mpr (h4of12 q (Or.inl hq1))
      exact hq.not_dvd_one ((Nat.coprime_mul_iff_left.mp hcopA).2.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl q) hdvd)
    · have hdvd := (prime_dvd_gaussianGammaProd_iff hp hp3 hMp).mpr (h4of12 p (Or.inr hp5))
      exact hp.not_dvd_one ((Nat.coprime_mul_iff_left.mp hcopA).1.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hdvd)
    · have hdvd := (prime_dvd_gaussianGammaProd_iff hq hq3 hMq).mpr (h4of12 q (Or.inr hq5))
      exact hq.not_dvd_one ((Nat.coprime_mul_iff_left.mp hcopA).2.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl q) hdvd)
  · intro hcopB
    rcases hpair with ⟨hp1, _⟩ | ⟨_, hq1⟩ | ⟨_, hq7⟩ | ⟨hp7, _⟩
    · have hdvd := (prime_dvd_eisensteinGammaProd_iff hp hp3 hMp).mpr (h3of12 p (Or.inl hp1))
      exact hp.not_dvd_one ((Nat.coprime_mul_iff_left.mp hcopB).1.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hdvd)
    · have hdvd := (prime_dvd_eisensteinGammaProd_iff hq hq3 hMq).mpr (h3of12 q (Or.inl hq1))
      exact hq.not_dvd_one ((Nat.coprime_mul_iff_left.mp hcopB).2.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl q) hdvd)
    · have hdvd := (prime_dvd_eisensteinGammaProd_iff hq hq3 hMq).mpr (h3of12 q (Or.inr hq7))
      exact hq.not_dvd_one ((Nat.coprime_mul_iff_left.mp hcopB).2.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl q) hdvd)
    · have hdvd := (prime_dvd_eisensteinGammaProd_iff hp hp3 hMp).mpr (h3of12 p (Or.inr hp7))
      exact hp.not_dvd_one ((Nat.coprime_mul_iff_left.mp hcopB).1.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hdvd)

end ExactFlickerTheorem.Research.ShiftedGammaPrimeRailsAndGoldbachBridge
