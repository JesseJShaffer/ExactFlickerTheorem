module

public import RiemannHypothesis.Research.Batch23AllDepthMellinCollarAndDipoleEngine
public import RiemannHypothesis.Research.CompletePrimeExContinuumDepthEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.PvenDipoleAbelGainAndHybridCollarEngine

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExContinuumDepthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExIteratedTowerEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.AdaptiveDepthStirlingAndKernelPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.Batch23MellinCollarAndTonelliPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.Batch23AllDepthMellinCollarAndDipoleEngine

@[expose] public section

/-!
# `GRH61b` — Pven-Wheel `#010`/`#013` Dipole Conservation, Abel Gain & Hybrid `SD2 / 2^k` Collar Engine
`P2-W1` Part 2: (1) `pvenWheelMask` / `pvenMaskedDipoleSum` / chiral mod-4 lanes & `#010`/`#013` conservation;
(2) `abel_dipole_collar_envelope_dominance` wired to `Batch23`; (3) `hybridSD2TwoKDepth` & `D_star` crossover
wired to `GRH47a` (`4^k` Split-Desert) and `GRH60c` (`1 / (4 * log 2) < 3 / (8 * log 2)`).
-/

/-- Indicator mask for numbers coprime to the Pven wheel modulus `W`. -/
public def pvenWheelMask (W n : ℕ) : ℤ := if Nat.Coprime n W then 1 else 0

/-- `#010`/`#013` wave-block dipole sum on `[t A, (t + 1) A)` masked by `pvenWheelMask W`. -/
public def pvenMaskedDipoleSum (A W : ℕ) (χZ : ℤ → ℤ) (t : ℕ) : ℤ :=
  ∑ r ∈ Finset.range A, (((t * A + r : ℕ) : ℤ) * pvenWheelMask W (t * A + r) * χZ ((t * A + r : ℕ) : ℤ))

/-- Positive chiral mod-4 lane (`(t * A + r) % 4 = 1`) of `pvenMaskedDipoleSum`. -/
public def pvenDipoleChiralPlus (A W : ℕ) (χZ : ℤ → ℤ) (t : ℕ) : ℤ :=
  ∑ r ∈ (Finset.range A).filter (fun r => (t * A + r) % 4 = 1),
    (((t * A + r : ℕ) : ℤ) * pvenWheelMask W (t * A + r) * χZ ((t * A + r : ℕ) : ℤ))

/-- Negative chiral mod-4 lane (`(t * A + r) % 4 = 3`) of `pvenMaskedDipoleSum`. -/
public def pvenDipoleChiralMinus (A W : ℕ) (χZ : ℤ → ℤ) (t : ℕ) : ℤ :=
  ∑ r ∈ (Finset.range A).filter (fun r => (t * A + r) % 4 = 3),
    (((t * A + r : ℕ) : ℤ) * pvenWheelMask W (t * A + r) * χZ ((t * A + r : ℕ) : ℤ))

private lemma lcm_eq_mul_of_coprime {D W : ℕ} (hcop : Nat.Coprime D W) : Nat.lcm D W = D * W :=
  Nat.dvd_antisymm (Nat.lcm_dvd (dvd_mul_right D W) (dvd_mul_left W D))
    (hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_left D W) (Nat.dvd_lcm_right D W))

private lemma pvenWheelMask_eq_moebius_sum {W : ℕ} (hW : 1 ≤ W) (n : ℕ) :
    pvenWheelMask W n =
      ∑ d ∈ W.divisors, if d ∣ n then (ArithmeticFunction.moebius d : ℤ) else 0 := by
  unfold pvenWheelMask
  have hgcd_ne : Nat.gcd n W ≠ 0 := fun h0 => by have := Nat.gcd_eq_zero_iff.mp h0; lia
  have hmob : (∑ d ∈ (Nat.gcd n W).divisors, (ArithmeticFunction.moebius d : ℤ)) =
      if Nat.gcd n W = 1 then 1 else 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd n W))
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h; exact h
  have hdiv_eq : (Nat.gcd n W).divisors = W.divisors.filter (fun d => d ∣ n) := by
    ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
    exact ⟨fun ⟨⟨hdn, hdW⟩, _⟩ => ⟨⟨hdW, by lia⟩, hdn⟩, fun ⟨⟨hdW, _⟩, hdn⟩ => ⟨⟨hdn, hdW⟩, hgcd_ne⟩⟩
  rw [← Finset.sum_filter, ← hdiv_eq, hmob]

private lemma sum_divisors_mul_coprime_int {m n : ℕ} (hcop : Nat.Coprime m n) (g : ℕ → ℤ) :
    ∑ d ∈ (m * n).divisors, g d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, g (a * b) := by
  by_cases hm0 : m = 0; · subst hm0; simp
  by_cases hn0 : n = 0; · subst hn0; simp
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun x _ => x.1 * x.2)
    (fun x hx => by simp only [Finset.mem_product, Nat.mem_divisors] at hx ⊢
                    exact ⟨mul_dvd_mul hx.1.1 hx.2.1, mul_ne_zero hm0 hn0⟩)
    (fun ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq => by
      dsimp only at heq; simp only [Finset.mem_product, Nat.mem_divisors] at h₁ h₂
      have ha_eq : a₁ = a₂ := Nat.dvd_antisymm
        ((Nat.Coprime.coprime_dvd_right h₂.2.1 (Nat.Coprime.coprime_dvd_left h₁.1.1 hcop)).dvd_of_dvd_mul_right
          (heq ▸ dvd_mul_right a₁ b₁))
        ((Nat.Coprime.coprime_dvd_right h₁.2.1 (Nat.Coprime.coprime_dvd_left h₂.1.1 hcop)).dvd_of_dvd_mul_right
          (heq.symm ▸ dvd_mul_right a₂ b₂))
      exact Prod.ext ha_eq (Nat.mul_left_cancel (Nat.pos_of_ne_zero fun h0 => hm0 (zero_dvd_iff.mp (h0 ▸ h₁.1.1))) (ha_eq ▸ heq)))
    (fun d hd => by obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hd).1
                    exact ⟨(a, b), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha, hm0⟩, Nat.mem_divisors.mpr ⟨hb, hn0⟩⟩, rfl⟩)
    (fun _ _ => rfl)).symm

private lemma prod_one_sub_eq_sum_moebius_mul_of_squarefree {W : ℕ} (hsq : Squarefree W)
    (χZ : ℤ → ℤ) (h1 : χZ 1 = 1) (hmul : ∀ a b : ℕ, χZ ((a * b : ℕ) : ℤ) = χZ (a : ℤ) * χZ (b : ℤ)) :
    ∑ d ∈ W.divisors, (ArithmeticFunction.moebius d : ℤ) * χZ (d : ℤ) =
      ∏ p ∈ W.primeFactors, (1 - χZ (p : ℤ)) := by
  have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
      ∑ d ∈ (∏ p ∈ S, p).divisors, (ArithmeticFunction.moebius d : ℤ) * χZ (d : ℤ) =
        ∏ p ∈ S, (1 - χZ (p : ℤ)) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Nat.divisors_one, Finset.sum_singleton,
        ArithmeticFunction.isMultiplicative_moebius.map_one, Nat.cast_one, h1, mul_one]
    | @insert p T hpT ih =>
      have hp : Nat.Prime p := hS p (Finset.mem_insert_self p T)
      have hT : ∀ q ∈ T, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime p (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hT q hq)).mpr (fun heq => hpT (heq ▸ hq))
      rw [Finset.prod_insert hpT, Finset.prod_insert hpT, sum_divisors_mul_coprime_int hcop]
      have hsum_eq : (∑ a ∈ p.divisors, ∑ b ∈ (∏ q ∈ T, q).divisors,
            (ArithmeticFunction.moebius (a * b) : ℤ) * χZ ((a * b : ℕ) : ℤ)) =
          (∑ a ∈ p.divisors, (ArithmeticFunction.moebius a : ℤ) * χZ (a : ℤ)) *
            (∑ b ∈ (∏ q ∈ T, q).divisors, (ArithmeticFunction.moebius b : ℤ) * χZ (b : ℤ)) := by
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
        have hcop_ab : Nat.Coprime a b :=
          (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors ha)).coprime_dvd_right (Nat.dvd_of_mem_divisors hb)
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_ab, hmul a b]; ring
      have hpdiv : p.divisors = {1, p} := by
        ext a; simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨ha, _⟩ => (Nat.dvd_prime hp).mp ha,
          fun h => h.elim (fun h1' => by subst h1'; exact ⟨one_dvd p, hp.ne_zero⟩)
            (fun hp' => by subst hp'; exact ⟨dvd_rfl, hp.ne_zero⟩)⟩
      have hp_sum : (∑ a ∈ p.divisors, (ArithmeticFunction.moebius a : ℤ) * χZ (a : ℤ)) = 1 - χZ (p : ℤ) := by
        rw [hpdiv, Finset.sum_pair hp.ne_one.symm, ArithmeticFunction.isMultiplicative_moebius.map_one,
          ArithmeticFunction.moebius_apply_prime hp]
        simp [h1]; ring
      rw [hsum_eq, hp_sum, ih hT]
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
  exact hgen W.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp

private lemma sum_range_filter_dvd_wave {D W d t : ℕ} (hd : d ∈ W.divisors) (hd_pos : 0 < d)
    (A : ℕ) (hA_eq : A = D * W) (g : ℕ → ℤ) :
    ∑ r ∈ Finset.range A, (if d ∣ t * A + r then g (t * A + r) else 0) =
      ∑ s ∈ Finset.range (D * (W / d)), g (d * (t * (D * (W / d)) + s)) := by
  have hdW : d ∣ W := Nat.dvd_of_mem_divisors hd
  have hAd : A = d * (D * (W / d)) := by
    calc A = D * W := hA_eq
      _ = D * (d * (W / d)) := by rw [Nat.mul_div_cancel' hdW]
      _ = d * (D * (W / d)) := by ring
  have hd_iff : ∀ r : ℕ, (d ∣ t * A + r) ↔ d ∣ r := fun r =>
    Nat.dvd_add_right (dvd_mul_of_dvd_right ⟨D * (W / d), hAd⟩ t)
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun r _ => r / d)
    (fun r hr => by simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
                    exact (Nat.div_lt_iff_lt_mul hd_pos).mpr (by rw [mul_comm, ← hAd]; exact hr.1))
    (fun r₁ hr₁ r₂ hr₂ heq => by
      simp only [Finset.mem_filter] at hr₁ hr₂
      calc r₁ = d * (r₁ / d) := (Nat.mul_div_cancel' ((hd_iff r₁).mp hr₁.2)).symm
        _ = d * (r₂ / d) := by rw [heq]
        _ = r₂ := Nat.mul_div_cancel' ((hd_iff r₂).mp hr₂.2))
    (fun s hs => ⟨d * s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (by rw [hAd]; exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hs) hd_pos),
      (hd_iff (d * s)).mpr (dvd_mul_right d s)⟩, Nat.mul_div_right s hd_pos⟩)
    (fun r hr => by
      have hmr : d * (r / d) = r := Nat.mul_div_cancel' ((hd_iff r).mp (Finset.mem_filter.mp hr).2)
      congr 1; calc t * A + r = t * (d * (D * (W / d))) + d * (r / d) := by rw [hAd, hmr]
        _ = d * (t * (D * (W / d)) + r / d) := by ring)

private lemma waveBlock_chi_zero_sum {D m : ℕ} (hD : 1 ≤ D) (_hm : 1 ≤ m) (χZ : ℤ → ℤ)
    (hper : ∀ x : ℤ, χZ (x + (D : ℤ)) = χZ x)
    (hzero : (∑ r ∈ Finset.range D, χZ (r : ℤ)) = 0) (t : ℕ) :
    ∑ s ∈ Finset.range (D * m), χZ ((t * (D * m) + s : ℕ) : ℤ) = 0 := by
  have hbij : ∑ s ∈ Finset.range (D * m), χZ ((t * (D * m) + s : ℕ) : ℤ) =
      ∑ p ∈ (Finset.range m) ×ˢ (Finset.range D), χZ ((t * (D * m) + (p.1 * D + p.2) : ℕ) : ℤ) := by
    refine (Finset.sum_bij (fun p _ => p.1 * D + p.2)
      (fun p hp => by rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
                      rw [Finset.mem_range] at hp1 hp2 ⊢; nlinarith)
      (fun p₁ hp₁ p₂ hp₂ heq => by
        rcases Finset.mem_product.mp hp₁ with ⟨_, h12⟩
        rcases Finset.mem_product.mp hp₂ with ⟨_, h22⟩
        rw [Finset.mem_range] at h12 h22
        have h2 : p₁.2 = p₂.2 := by
          have := congrArg (· % D) heq
          simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h12, Nat.mod_eq_of_lt h22] using this
        exact Prod.ext (by nlinarith) h2)
      (fun s hs => by rw [Finset.mem_range] at hs
                      exact ⟨(s / D, s % D), Finset.mem_product.mpr ⟨Finset.mem_range.mpr
                        ((Nat.div_lt_iff_lt_mul (by lia : 0 < D)).mpr (by rwa [mul_comm])),
                        Finset.mem_range.mpr (Nat.mod_lt s (by lia))⟩, by rw [mul_comm]; exact Nat.div_add_mod s D⟩)
      (fun _ _ => rfl)).symm
  rw [hbij, Finset.sum_product]
  refine Finset.sum_eq_zero fun q _ => ?_
  have hterm : ∀ u ∈ Finset.range D, χZ ((t * (D * m) + (q * D + u) : ℕ) : ℤ) = χZ (u : ℤ) := fun u _ => by
    have harg : ((t * (D * m) + (q * D + u) : ℕ) : ℤ) = (u : ℤ) + ((t * m + q : ℕ) : ℤ) * (D : ℤ) := by
      push_cast; ring
    rw [harg, periodic_add_mul_int D χZ hper]
  rw [Finset.sum_congr rfl hterm, hzero]

private lemma sum_pvenMask_eq_moebius_slice {W A t : ℕ} (hW : 1 ≤ W) (f : ℕ → ℤ) :
    ∑ r ∈ Finset.range A, pvenWheelMask W (t * A + r) * f (t * A + r) =
      ∑ d ∈ W.divisors, (ArithmeticFunction.moebius d : ℤ) *
        ∑ r ∈ Finset.range A, (if d ∣ t * A + r then f (t * A + r) else 0) := by
  calc ∑ r ∈ Finset.range A, pvenWheelMask W (t * A + r) * f (t * A + r)
      = ∑ r ∈ Finset.range A, ∑ d ∈ W.divisors,
          (if d ∣ t * A + r then (ArithmeticFunction.moebius d : ℤ) * f (t * A + r) else 0) :=
        Finset.sum_congr rfl fun r _ => by
          rw [pvenWheelMask_eq_moebius_sum hW, Finset.sum_mul]
          exact Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
    _ = ∑ d ∈ W.divisors, ∑ r ∈ Finset.range A,
          (if d ∣ t * A + r then (ArithmeticFunction.moebius d : ℤ) * f (t * A + r) else 0) :=
        Finset.sum_comm
    _ = ∑ d ∈ W.divisors, (ArithmeticFunction.moebius d : ℤ) *
          ∑ r ∈ Finset.range A, (if d ∣ t * A + r then f (t * A + r) else 0) :=
        Finset.sum_congr rfl fun d _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by split_ifs <;> ring

private lemma pven_waveBlock_zero_sum_aux (D W : ℕ) (hD : 1 ≤ D) (hW : 1 ≤ W) (hcop : Nat.Coprime D W)
    (χZ : ℤ → ℤ) (hper : ∀ x : ℤ, χZ (x + (D : ℤ)) = χZ x)
    (hzero : (∑ r ∈ Finset.range D, χZ (r : ℤ)) = 0)
    (hmul : ∀ a b : ℕ, χZ ((a * b : ℕ) : ℤ) = χZ (a : ℤ) * χZ (b : ℤ)) (t : ℕ) :
    let A := Nat.lcm D W
    ∑ r ∈ Finset.range A, pvenWheelMask W (t * A + r) * χZ ((t * A + r : ℕ) : ℤ) = 0 := by
  dsimp only
  set A := Nat.lcm D W
  have hA_eq : A = D * W := lcm_eq_mul_of_coprime hcop
  rw [sum_pvenMask_eq_moebius_slice hW (fun n => χZ (n : ℤ))]
  refine Finset.sum_eq_zero fun d hd => ?_
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hm_pos : 1 ≤ W / d := Nat.div_pos (Nat.le_of_dvd hW (Nat.dvd_of_mem_divisors hd)) hd_pos
  rw [sum_range_filter_dvd_wave hd hd_pos A hA_eq (fun n => χZ (n : ℤ))]
  have hinner : ∑ s ∈ Finset.range (D * (W / d)), χZ ((d * (t * (D * (W / d)) + s) : ℕ) : ℤ) = 0 := by
    simp_rw [hmul d _, ← Finset.mul_sum, waveBlock_chi_zero_sum hD hm_pos χZ hper hzero t, mul_zero]
  rw [hinner, mul_zero]

private lemma pven_waveBlock_dipole_aux (D W : ℕ) (hD : 1 ≤ D) (hW : 1 ≤ W) (hsq : Squarefree W)
    (hcop : Nat.Coprime D W) (χZ : ℤ → ℤ) (h_D : ℤ)
    (hper : ∀ x : ℤ, χZ (x + (D : ℤ)) = χZ x) (hzero : (∑ r ∈ Finset.range D, χZ (r : ℤ)) = 0)
    (h1 : χZ 1 = 1) (hmul : ∀ a b : ℕ, χZ ((a * b : ℕ) : ℤ) = χZ (a : ℤ) * χZ (b : ℤ))
    (hW0 : (∑ r ∈ Finset.Ico 1 D, (r : ℤ) * χZ (r : ℤ)) = -(D : ℤ) * h_D) (t : ℕ) :
    let A := Nat.lcm D W
    pvenMaskedDipoleSum A W χZ t = -((A : ℤ) * h_D) * ∏ p ∈ W.primeFactors, (1 - χZ (p : ℤ)) := by
  dsimp only
  set A := Nat.lcm D W
  have hA_eq : A = D * W := lcm_eq_mul_of_coprime hcop
  unfold pvenMaskedDipoleSum
  have hrew : ∑ r ∈ Finset.range A, (((t * A + r : ℕ) : ℤ) * pvenWheelMask W (t * A + r) * χZ ((t * A + r : ℕ) : ℤ)) =
      ∑ r ∈ Finset.range A, pvenWheelMask W (t * A + r) * (((t * A + r : ℕ) : ℤ) * χZ ((t * A + r : ℕ) : ℤ)) :=
    Finset.sum_congr rfl fun r _ => by ring
  rw [hrew, sum_pvenMask_eq_moebius_slice hW (fun n => (n : ℤ) * χZ (n : ℤ))]
  have hslice : ∀ d ∈ W.divisors,
      (ArithmeticFunction.moebius d : ℤ) *
        ∑ r ∈ Finset.range A, (if d ∣ t * A + r then ((t * A + r : ℕ) : ℤ) * χZ ((t * A + r : ℕ) : ℤ) else 0) =
        -((A : ℤ) * h_D) * ((ArithmeticFunction.moebius d : ℤ) * χZ (d : ℤ)) := fun d hd => by
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hdW : d ∣ W := Nat.dvd_of_mem_divisors hd
    have hm_pos : 1 ≤ W / d := Nat.div_pos (Nat.le_of_dvd hW hdW) hd_pos
    have hcop_m : Nat.Coprime D (W / d) := hcop.coprime_dvd_right ⟨d, by rw [mul_comm, Nat.mul_div_cancel' hdW]⟩
    have h23 := anchored_waveBlock_dipole_conservation_010_013.2.1 D (W / d) hD hm_pos χZ h_D hper hzero hW0 (t : ℤ)
    rw [lcm_eq_mul_of_coprime hcop_m, Nat.mul_div_right (W / d) (by lia : 0 < D)] at h23
    rw [sum_range_filter_dvd_wave hd hd_pos A hA_eq (fun n => (n : ℤ) * χZ (n : ℤ))]
    have hfac : ∑ s ∈ Finset.range (D * (W / d)),
          ((d * (t * (D * (W / d)) + s) : ℕ) : ℤ) * χZ ((d * (t * (D * (W / d)) + s) : ℕ) : ℤ) =
        (d : ℤ) * χZ (d : ℤ) * ∑ s ∈ Finset.range (D * (W / d)),
          ((t : ℤ) * ((D * (W / d) : ℕ) : ℤ) + (s : ℤ)) * χZ ((t : ℤ) * ((D * (W / d) : ℕ) : ℤ) + (s : ℤ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
      have hcast : ((t * (D * (W / d)) + s : ℕ) : ℤ) = (t : ℤ) * ((D * (W / d) : ℕ) : ℤ) + (s : ℤ) := by push_cast; ring
      rw [hmul d _, Nat.cast_mul, hcast]; ring
    have hdm : ((d : ℤ) * ((W / d : ℕ) : ℤ)) * (D : ℤ) = (A : ℤ) := by
      exact_mod_cast (show d * (W / d) * D = A by rw [Nat.mul_div_cancel' hdW, mul_comm, hA_eq])
    rw [hfac, h23]
    calc (ArithmeticFunction.moebius d : ℤ) * ((d : ℤ) * χZ (d : ℤ) * (-((W / d : ℕ) : ℤ) * (D : ℤ) * h_D))
        = -(((d : ℤ) * ((W / d : ℕ) : ℤ)) * (D : ℤ) * h_D) * ((ArithmeticFunction.moebius d : ℤ) * χZ (d : ℤ)) := by ring
      _ = -((A : ℤ) * h_D) * ((ArithmeticFunction.moebius d : ℤ) * χZ (d : ℤ)) := by rw [hdm]
  rw [Finset.sum_congr rfl hslice, ← Finset.mul_sum,
    prod_one_sub_eq_sum_moebius_mul_of_squarefree hsq χZ h1 hmul]

/-- **Pven-Wheel `#010`/`#013` Dipole Conservation & Chiral Antipodal Cancellation (`GRH61b.1`):** -/
public theorem pven_wheel_dipole_conservation_010_013_and_chiral_antipodal :
    (∀ (W n : ℕ), 1 ≤ W →
      pvenWheelMask W n =
        ∑ d ∈ W.divisors, if d ∣ n then (ArithmeticFunction.moebius d : ℤ) else 0) ∧
    (∀ (D W : ℕ), 1 ≤ D → 1 ≤ W → Nat.Coprime D W → ∀ (χZ : ℤ → ℤ),
      (∀ x : ℤ, χZ (x + (D : ℤ)) = χZ x) →
      (∑ r ∈ Finset.range D, χZ (r : ℤ)) = 0 →
      (∀ a b : ℕ, χZ ((a * b : ℕ) : ℤ) = χZ (a : ℤ) * χZ (b : ℤ)) →
      let A := Nat.lcm D W
      ∀ t : ℕ, ∑ r ∈ Finset.range A, pvenWheelMask W (t * A + r) * χZ ((t * A + r : ℕ) : ℤ) = 0) ∧
    (∀ (D W : ℕ), 1 ≤ D → 1 ≤ W → Squarefree W → Nat.Coprime D W →
      ∀ (χZ : ℤ → ℤ) (h_D : ℤ),
      (∀ x : ℤ, χZ (x + (D : ℤ)) = χZ x) →
      (∑ r ∈ Finset.range D, χZ (r : ℤ)) = 0 → χZ 1 = 1 →
      (∀ a b : ℕ, χZ ((a * b : ℕ) : ℤ) = χZ (a : ℤ) * χZ (b : ℤ)) →
      (∑ r ∈ Finset.Ico 1 D, (r : ℤ) * χZ (r : ℤ)) = -(D : ℤ) * h_D →
      let A := Nat.lcm D W
      ∀ t : ℕ, pvenMaskedDipoleSum A W χZ t = -((A : ℤ) * h_D) * ∏ p ∈ W.primeFactors, (1 - χZ (p : ℤ))) ∧
    ((∀ (A W : ℕ) (χZ : ℤ → ℤ) (t : ℕ),
        pvenMaskedDipoleSum A W χZ t = pvenDipoleChiralPlus A W χZ t +
          ∑ r ∈ (Finset.range A).filter (fun r => (t * A + r) % 4 ≠ 1),
            (((t * A + r : ℕ) : ℤ) * pvenWheelMask W (t * A + r) * χZ ((t * A + r : ℕ) : ℤ))) ∧
      (∀ (A W : ℕ), 2 ∣ W → ∀ (χZ : ℤ → ℤ) (t : ℕ),
        pvenMaskedDipoleSum A W χZ t = pvenDipoleChiralPlus A W χZ t + pvenDipoleChiralMinus A W χZ t) ∧
      (∀ (D W : ℕ), 1 ≤ D → 1 ≤ W → Squarefree W → Nat.Coprime D W →
        ∀ (χZ : ℤ → ℤ) (h_D : ℤ),
        (∀ x : ℤ, χZ (x + (D : ℤ)) = χZ x) →
        (∑ r ∈ Finset.range D, χZ (r : ℤ)) = 0 → χZ 1 = 1 →
        (∀ a b : ℕ, χZ ((a * b : ℕ) : ℤ) = χZ (a : ℤ) * χZ (b : ℤ)) →
        (∑ r ∈ Finset.Ico 1 D, (r : ℤ) * χZ (r : ℤ)) = -(D : ℤ) * h_D →
        (∃ p ∈ W.primeFactors, χZ (p : ℤ) = 1) →
        let A := Nat.lcm D W
        ∀ t : ℕ, pvenMaskedDipoleSum A W χZ t = 0 ∧
          (2 ∣ W → pvenDipoleChiralPlus A W χZ t = -pvenDipoleChiralMinus A W χZ t))) ∧
    (∀ {D W : ℕ}, 2 ≤ D → 1 ≤ W → Squarefree W → Nat.Coprime D W →
      ∀ {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (h_D : ℤ),
      χ.Odd → IsRealCharLift D χ χZ →
      (∑ r ∈ Finset.Ico 1 D, (r : ℤ) * χZ (r : ℤ)) = -(D : ℤ) * h_D →
      let A := Nat.lcm D W
      ∀ t : ℕ,
        (∑ r ∈ Finset.range A, pvenWheelMask W (t * A + r) * χZ ((t * A + r : ℕ) : ℤ) = 0) ∧
        pvenMaskedDipoleSum A W χZ t = -((A : ℤ) * h_D) * ∏ p ∈ W.primeFactors, (1 - χZ (p : ℤ))) := by
  have hchiral1 : ∀ (A W : ℕ) (χZ : ℤ → ℤ) (t : ℕ),
      pvenMaskedDipoleSum A W χZ t = pvenDipoleChiralPlus A W χZ t +
        ∑ r ∈ (Finset.range A).filter (fun r => (t * A + r) % 4 ≠ 1),
          (((t * A + r : ℕ) : ℤ) * pvenWheelMask W (t * A + r) * χZ ((t * A + r : ℕ) : ℤ)) := fun A W χZ t => by
    unfold pvenMaskedDipoleSum pvenDipoleChiralPlus
    exact (Finset.sum_filter_add_sum_filter_not (Finset.range A) (fun r => (t * A + r) % 4 = 1) _).symm
  have hchiral2 : ∀ (A W : ℕ), 2 ∣ W → ∀ (χZ : ℤ → ℤ) (t : ℕ),
      pvenMaskedDipoleSum A W χZ t = pvenDipoleChiralPlus A W χZ t + pvenDipoleChiralMinus A W χZ t := by
    intro A W h2W χZ t
    rw [hchiral1 A W χZ t]; congr 1; unfold pvenDipoleChiralMinus
    have hsub : (Finset.range A).filter (fun r => (t * A + r) % 4 = 3) ⊆
        (Finset.range A).filter (fun r => (t * A + r) % 4 ≠ 1) := fun r hr => by
      simp only [Finset.mem_filter] at hr ⊢; exact ⟨hr.1, by lia⟩
    rw [← Finset.sum_subset hsub]
    intro r hr hnot; simp only [Finset.mem_filter] at hr hnot
    have hne3 : (t * A + r) % 4 ≠ 3 := fun h => hnot ⟨hr.1, h⟩
    have h2n : 2 ∣ t * A + r := Nat.dvd_of_mod_eq_zero (by lia)
    have hncop : ¬ Nat.Coprime (t * A + r) W := fun hcop => by
      have h21 : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd h2n h2W; lia
    simp [pvenWheelMask, hncop]
  refine ⟨fun W n hW => pvenWheelMask_eq_moebius_sum hW n, pven_waveBlock_zero_sum_aux,
    pven_waveBlock_dipole_aux, ⟨hchiral1, hchiral2, ?_⟩, ?_⟩
  · intro D W hD hW hsq hcop χZ h_D hper hzero h1 hmul hW0 ⟨p, hpW, hp1⟩ A t
    have hzero_dip : pvenMaskedDipoleSum A W χZ t = 0 := by
      rw [pven_waveBlock_dipole_aux D W hD hW hsq hcop χZ h_D hper hzero h1 hmul hW0 t,
        Finset.prod_eq_zero hpW (by rw [hp1, sub_self]), mul_zero]
    exact ⟨hzero_dip, fun h2W => by have hsum := hchiral2 A W h2W χZ t; linarith⟩
  · intro D W hD2 hW hsq hcop χ χZ h_D hodd hlift hW0 A t
    have hprops := isRealCharLift_props hD2 hlift
    have h22 := anchored_waveBlock_dipole_conservation_010_013.2.2 hD2 hodd hlift
    exact ⟨pven_waveBlock_zero_sum_aux D W (by lia) hW hcop χZ h22.1 h22.2 hprops.2.2.2.2.2 t,
      pven_waveBlock_dipole_aux D W (by lia) hW hsq hcop χZ h_D h22.1 h22.2 hprops.2.1 hprops.2.2.2.2.2 hW0 t⟩

-- ============================================================================
-- SECTION 2: ABEL DIPOLE COLLAR ENVELOPE DOMINANCE (`k_abel ≤ k_div`)
-- ============================================================================

private lemma nat_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; lia

private lemma exists_collar_depth {σ c_σ K : ℝ} (hσ1 : σ < 1) (_hK : 0 ≤ K) (hc : c_σ < 0) :
    ∃ k : ℕ, c_σ + K / ((3 / 2 - σ) * (2 : ℝ) ^ k) < 0 := by
  have h1m : 0 < 3 / 2 - σ := by linarith
  have hden_pos : 0 < (-c_σ) * (3 / 2 - σ) := mul_pos (by linarith) h1m
  set k : ℕ := Nat.ceil (K / ((-c_σ) * (3 / 2 - σ))) + 1
  have hk_gt : K / ((-c_σ) * (3 / 2 - σ)) < (k : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast Nat.lt_succ_self _)
  have h2k_gt : K / ((-c_σ) * (3 / 2 - σ)) < (2 : ℝ) ^ k :=
    lt_trans hk_gt (by exact_mod_cast nat_lt_two_pow k)
  have hmul : K < (-c_σ) * ((3 / 2 - σ) * (2 : ℝ) ^ k) := by
    have h1 := (div_lt_iff₀ hden_pos).mp h2k_gt; linarith
  exact ⟨k, by linarith [(div_lt_iff₀ (mul_pos h1m (by positivity))).mpr hmul]⟩

/-- **Abel Dipole Collar Envelope Dominance & `Batch23` Wiring (`GRH61b.2`):** -/
public theorem abel_dipole_collar_envelope_dominance :
    (∀ {σ c_σ K_abel K_div : ℝ}, 1 / 2 < σ → σ < 1 → 0 ≤ K_abel → K_abel ≤ K_div → c_σ < 0 →
      ∀ k : ℕ, c_σ + K_div / ((3 / 2 - σ) * (2 : ℝ) ^ k) < 0 →
        c_σ + K_abel / ((3 / 2 - σ) * (2 : ℝ) ^ k) < 0) ∧
    (∀ {σ c_σ K_abel K_div : ℝ}, 1 / 2 < σ → σ < 1 → 0 ≤ K_abel → K_abel ≤ K_div → c_σ < 0 →
      (∃ k : ℕ, c_σ + K_div / ((3 / 2 - σ) * (2 : ℝ) ^ k) < 0) ∧
      (∃ k : ℕ, c_σ + K_abel / ((3 / 2 - σ) * (2 : ℝ) ^ k) < 0) ∧
      ∀ k_div : ℕ, c_σ + K_div / ((3 / 2 - σ) * (2 : ℝ) ^ k_div) < 0 →
        ∃ k_abel : ℕ, k_abel ≤ k_div ∧
          ∀ k : ℕ, k_abel ≤ k → c_σ + K_abel / ((3 / 2 - σ) * (2 : ℝ) ^ k) < 0) ∧
    (∀ {x L P2 P2sig σ K_abel : ℝ} {a_o a_A : ℕ → ℝ},
      0 < x → 0 < L → 0 < P2 → 0 ≤ P2sig → 1 / 2 < σ → σ < 1 →
      (∀ n : ℕ, 1 ≤ n → 0 ≤ a_o n) →
      (∀ n : ℕ, 1 ≤ n → 0 ≤ a_A n ∧ a_A n ≤ (n.divisors.card : ℝ)) →
      0 ≤ K_abel → K_abel ≤ collarEnvelopeK x L P2 →
      (∀ k : ℕ, reindexedNormCollar k x L P2 P2sig σ a_o a_A ≤
        collarPoleCoeff P2 P2sig σ + K_abel / ((3 / 2 - σ) * (2 : ℝ) ^ k)) →
      (∀ k : ℕ, reindexedNormCollar k x L P2 P2sig σ a_o a_A ≤
        collarPoleCoeff P2 P2sig σ + collarEnvelopeK x L P2 / ((3 / 2 - σ) * (2 : ℝ) ^ k)) ∧
      (∀ k₀ : ℕ, collarEnvelopeK x L P2 < (-collarPoleCoeff P2 P2sig σ) * (3 / 2 - σ) * (2 : ℝ) ^ k₀ →
        ∀ k : ℕ, k₀ ≤ k → reindexedNormCollar k x L P2 P2sig σ a_o a_A < 0) ∧
      (∀ k₀ : ℕ, K_abel < (-collarPoleCoeff P2 P2sig σ) * (3 / 2 - σ) * (2 : ℝ) ^ k₀ →
        ∀ k : ℕ, k₀ ≤ k → reindexedNormCollar k x L P2 P2sig σ a_o a_A < 0)) := by
  have hmono : ∀ {σ c_σ K_abel K_div : ℝ}, 1 / 2 < σ → σ < 1 → 0 ≤ K_abel → K_abel ≤ K_div → c_σ < 0 →
      ∀ k : ℕ, c_σ + K_div / ((3 / 2 - σ) * (2 : ℝ) ^ k) < 0 →
        c_σ + K_abel / ((3 / 2 - σ) * (2 : ℝ) ^ k) < 0 := fun {σ c_σ K_abel K_div} _ hσ1 _ hle _ k hdiv => by
    have hfrac := div_le_div_of_nonneg_right hle (mul_pos (by linarith only [hσ1] : 0 < 3 / 2 - σ) (by positivity) : 0 < (3 / 2 - σ) * (2 : ℝ) ^ k).le
    linarith
  refine ⟨hmono, fun {σ c_σ K_abel K_div} hσ0 hσ1 hKab hle hc => ?_,
      fun {x L P2 P2sig σ K_abel a_o a_A} hx hL hP2 hP2sig hσ0 hσ1 ha_o ha_A hKab hKle hAb_ub => ?_⟩
  · have hEx_div := exists_collar_depth hσ1 (le_trans hKab hle) hc (K := K_div)
    have hEx_ab := exists_collar_depth hσ1 hKab hc (K := K_abel)
    refine ⟨hEx_div, hEx_ab, fun k_div hkdiv => ?_⟩
    set k_abel : ℕ := Nat.find hEx_ab
    have hk_spec : c_σ + K_abel / ((3 / 2 - σ) * (2 : ℝ) ^ k_abel) < 0 := Nat.find_spec hEx_ab
    have hk_le : k_abel ≤ k_div := by
      by_contra! hlt
      exact Nat.find_min hEx_ab hlt (hmono hσ0 hσ1 hKab hle hc k_div hkdiv)
    refine ⟨k_abel, hk_le, fun k hk => ?_⟩
    have hden_le : (3 / 2 - σ) * (2 : ℝ) ^ k_abel ≤ (3 / 2 - σ) * (2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk) (by linarith)
    linarith [div_le_div_of_nonneg_left hKab (mul_pos (by linarith) (by positivity)) hden_le]
  · have h12 : 1 - (σ - 1 / 2) = 3 / 2 - σ := by ring
    refine ⟨fun k => by have h := batch23_allDepth_collar_negativity_and_order8_cert.2.2.1 k hx hL hP2 hP2sig hσ0 hσ1 ha_o ha_A; rwa [h12] at h,
      fun k₀ hk₀ k hk => batch23_allDepth_collar_negativity_and_order8_cert.2.2.2.1 k₀ hx hL hP2 hP2sig hσ0 hσ1 ha_o ha_A (by rwa [h12]) k hk,
      fun k₀ hk₀ k hk => ?_⟩
    have h1m : 0 < 3 / 2 - σ := by linarith
    have hc_pos : 0 < -collarPoleCoeff P2 P2sig σ := by
      by_contra hle
      have hnonpos : (-collarPoleCoeff P2 P2sig σ) * (3 / 2 - σ) * (2 : ℝ) ^ k₀ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) h1m.le) (by positivity)
      linarith
    have hden_le : (3 / 2 - σ) * (2 : ℝ) ^ k₀ ≤ (3 / 2 - σ) * (2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk) h1m.le
    have hfrac_le := div_le_div_of_nonneg_left hKab (mul_pos h1m (by positivity)) hden_le
    have hlt_neg : K_abel / ((3 / 2 - σ) * (2 : ℝ) ^ k₀) < -collarPoleCoeff P2 P2sig σ := by
      rw [div_lt_iff₀ (mul_pos h1m (by positivity))]; linarith
    linarith [hAb_ub k]

-- ============================================================================
-- SECTION 3: HYBRID `SD2 / 2^k` COLLAR CROSSOVER & OPTIMAL TONELLI SLOPE
-- ============================================================================

/-- Hybrid adaptive depth choosing the sharper of `GRH47a` (`4^k` Split-Desert `k_SD2`)
    and `GRH60c` (`2^k` Mellin-Collar `k_2k`). -/
public def hybridSD2TwoKDepth (k_SD2 k_2k : ℕ) : ℕ :=
  min k_SD2 k_2k

private lemma rpow_one_fourth_pow_four {D : ℝ} (hD : 0 ≤ D) : (D ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = D := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hD]; norm_num

private lemma four_pow_le_iff_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (4 : ℕ) ≤ y ^ (4 : ℕ) ↔ x ≤ y := by
  constructor
  · intro hpow; by_contra! hgt
    have h2 : y ^ 2 < x ^ 2 := by nlinarith
    have h4 : (y ^ 2) ^ 2 < (x ^ 2) ^ 2 := by nlinarith [sq_nonneg y]
    linarith [show x ^ (4 : ℕ) = (x ^ 2) ^ 2 by ring, show y ^ (4 : ℕ) = (y ^ 2) ^ 2 by ring]
  · intro hxy; have h2 : x ^ 2 ≤ y ^ 2 := by nlinarith
    nlinarith [show x ^ (4 : ℕ) = (x ^ 2) ^ 2 by ring, show y ^ (4 : ℕ) = (y ^ 2) ^ 2 by ring]

private lemma hybrid_crossover_iff {A_2k M_2k A_SD2 M_SD2 L D : ℝ}
    (hA2k : 0 < A_2k) (hM2k : 0 < M_2k) (hASD : 0 < A_SD2) (hMSD : 0 < M_SD2) (hL : 0 < L) (hD : 2 ≤ D) :
    M_SD2 * (A_SD2 * D ^ (3 / 4 : ℝ) / L) ≤ (M_2k * (A_2k * D ^ (1 / 4 : ℝ) / L)) ^ 2 ↔
      D ≤ ((A_2k * M_2k) ^ 2 / (A_SD2 * M_SD2 * L)) ^ (4 : ℕ) := by
  have hD_pos : 0 < D := by linarith
  have hD14_pos : 0 < D ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hD_pos _
  have hD12_sq : (D ^ (1 / 4 : ℝ)) ^ 2 = D ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]; norm_num
  have hD34_eq : D ^ (3 / 4 : ℝ) = D ^ (1 / 2 : ℝ) * D ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hD_pos]; norm_num
  have hLHS_eq : M_SD2 * (A_SD2 * D ^ (3 / 4 : ℝ) / L) =
      (A_SD2 * M_SD2 * L * D ^ (1 / 4 : ℝ)) * (D ^ (1 / 2 : ℝ) / L ^ 2) := by
    rw [hD34_eq]; field_simp [hL.ne']
  have hRHS_eq : (M_2k * (A_2k * D ^ (1 / 4 : ℝ) / L)) ^ 2 =
      ((A_2k * M_2k) ^ 2) * (D ^ (1 / 2 : ℝ) / L ^ 2) := by
    rw [mul_pow, div_pow, mul_pow, hD12_sq]; ring
  have hfac_pos : 0 < D ^ (1 / 2 : ℝ) / L ^ 2 := by positivity
  have hden_pos : 0 < A_SD2 * M_SD2 * L := by positivity
  have hmul_iff : ∀ a b : ℝ, a * (D ^ (1 / 2 : ℝ) / L ^ 2) ≤ b * (D ^ (1 / 2 : ℝ) / L ^ 2) ↔ a ≤ b := fun a b =>
    ⟨fun h => le_of_mul_le_mul_right h hfac_pos, fun h => mul_le_mul_of_nonneg_right h hfac_pos.le⟩
  have hstep1 : M_SD2 * (A_SD2 * D ^ (3 / 4 : ℝ) / L) ≤ (M_2k * (A_2k * D ^ (1 / 4 : ℝ) / L)) ^ 2 ↔
      D ^ (1 / 4 : ℝ) ≤ (A_2k * M_2k) ^ 2 / (A_SD2 * M_SD2 * L) := by
    rw [hLHS_eq, hRHS_eq, hmul_iff, mul_comm (A_SD2 * M_SD2 * L), ← le_div_iff₀ hden_pos]
  rw [hstep1, ← four_pow_le_iff_nonneg hD14_pos.le (by positivity), rpow_one_fourth_pow_four hD_pos.le]

/-- **Hybrid `SD2 / 2^k` Collar Crossover Dominance (`GRH61b.3`):** -/
public theorem hybrid_sd2_twoK_collar_crossover_dominance :
    (∀ {A_2k M_2k A_SD2 M_SD2 L D : ℝ},
      0 < A_2k → 0 < M_2k → 0 < A_SD2 → 0 < M_SD2 → 0 < L → 2 ≤ D →
      let K_2k := A_2k * D ^ (1 / 4 : ℝ) / L
      let K_SD2 := A_SD2 * D ^ (3 / 4 : ℝ) / L
      let R_2k := M_2k * K_2k
      let D_star := ((A_2k * M_2k) ^ 2 / (A_SD2 * M_SD2 * L)) ^ (4 : ℕ)
      M_SD2 * K_SD2 ≤ R_2k ^ 2 ↔ D ≤ D_star) ∧
    (∀ k_SD2 k_2k : ℕ,
      hybridSD2TwoKDepth k_SD2 k_2k ≤ k_SD2 ∧ hybridSD2TwoKDepth k_SD2 k_2k ≤ k_2k) ∧
    (∀ {A_2k M_2k A_SD2 M_SD2 L D : ℝ} (k_2k : ℕ),
      0 < A_2k → 0 < M_2k → 0 < A_SD2 → 0 < M_SD2 → 0 < L → 2 ≤ D →
      D ≤ ((A_2k * M_2k) ^ 2 / (A_SD2 * M_SD2 * L)) ^ (4 : ℕ) →
      M_2k * (A_2k * D ^ (1 / 4 : ℝ) / L) < (2 : ℝ) ^ k_2k →
      M_SD2 * (A_SD2 * D ^ (3 / 4 : ℝ) / L) < (4 : ℝ) ^ k_2k) ∧
    (∀ (k_SD2 k_2k D P_split : ℕ), 2 ≤ D → 2 ≤ P_split →
      ∀ {χZ : ℤ → ℤ}, QuadMultCharZ χZ → (∀ z : ℤ, |(χZ z : ℝ)| ≤ 1) →
      (∀ p : ℕ, Nat.Prime p → p < P_split → χZ (p : ℤ) = -1) →
      ∀ {h wD L1 : ℝ}, 0 < h → 0 < wD → 0 < L1 →
      h = wD * Real.sqrt (D : ℝ) * L1 / (2 * Real.pi) →
      ((riemannZeta 2).re * (Real.sqrt Real.pi / 2)) * (2 / Real.exp 1) ^ 2 *
          (1 + 9 / (P_split : ℝ)) * (2 * Real.pi / Real.sqrt (D : ℝ)) ^ (-(3 / 2 : ℝ)) / L1 < (4 : ℝ) ^ k_SD2 →
      9 * ((riemannZeta 2).re * (Real.sqrt Real.pi / 2)) /
          (Real.exp 1 * L1 * Real.sqrt (2 * Real.pi / Real.sqrt (D : ℝ))) < (2 : ℝ) ^ k_2k →
      ∀ v ∈ Set.Ioc (0 : ℝ) 1,
        0 < completePrimeExMDTower (hybridSD2TwoKDepth k_SD2 k_2k) D h wD χZ v) ∧
    (1 / 4 < 1 / (4 * Real.log 2) ∧
      1 / (4 * Real.log 2) < 3 / (8 * Real.log 2) ∧
      psiAdaptive (1 / (4 * Real.log 2)) < 0 ∧
      psiAdaptive (3 / (8 * Real.log 2)) < 0) := by
  refine ⟨fun hA2k hM2k hASD hMSD hL hD => hybrid_crossover_iff hA2k hM2k hASD hMSD hL hD,
    fun k_SD2 k_2k => ⟨Nat.min_le_left k_SD2 k_2k, Nat.min_le_right k_SD2 k_2k⟩,
    fun {A_2k M_2k A_SD2 M_SD2 L D} k_2k hA2k hM2k hASD hMSD hL hD hle hlt => ?_,
    fun k_SD2 k_2k D P_split hD2 hP2 χZ hχ habs hdesert h wD L1 hh hwD hL1 hL1_eq hSD2 h2k v hv => ?_, ?_⟩
  · have hx := (hybrid_crossover_iff hA2k hM2k hASD hMSD hL hD).mpr hle
    have hR_nn : 0 ≤ M_2k * (A_2k * D ^ (1 / 4 : ℝ) / L) := by
      have _hD_pos : 0 < D := by linarith
      positivity
    have hsq : (M_2k * (A_2k * D ^ (1 / 4 : ℝ) / L)) ^ 2 < ((2 : ℝ) ^ k_2k) ^ 2 := by nlinarith
    have h4eq : ((2 : ℝ) ^ k_2k) ^ 2 = (4 : ℝ) ^ k_2k := by
      rw [← pow_mul, mul_comm k_2k 2, pow_mul]; norm_num
    linarith
  · rcases le_total k_SD2 k_2k with hle | hle
    · rw [hybridSD2TwoKDepth, min_eq_left hle]
      exact completePrimeExMDTower_split_desert_sharpened_continuum_positivity
        k_SD2 D P_split hD2 hP2 hχ habs hdesert hh hwD hL1 hL1_eq hSD2 v hv
    · rw [hybridSD2TwoKDepth, min_eq_right hle]
      exact (completePrimeExMDTower_uniform_continuum_positivity
        k_2k D hD2 hχ habs hh hwD hL1 hL1_eq).2 h2k v hv
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hc1 : 1 / 4 < 1 / (4 * Real.log 2) := by rw [lt_div_iff₀ (by positivity)]; linarith
    have hc12 : 1 / (4 * Real.log 2) < 3 / (8 * Real.log 2) := by
      have hdiff : 3 / (8 * Real.log 2) - 1 / (4 * Real.log 2) = 1 / (8 * Real.log 2) := by
        field_simp [hlog2_pos.ne']; ring
      have : 0 < 1 / (8 * Real.log 2) := by positivity
      linarith
    exact ⟨hc1, hc12, psiAdaptive_properties.2.1 _ hc1, psiAdaptive_properties.2.1 _ (lt_trans hc1 hc12)⟩

end

#print axioms pvenWheelMask
#print axioms pvenMaskedDipoleSum
#print axioms pvenDipoleChiralPlus
#print axioms pvenDipoleChiralMinus
#print axioms pven_wheel_dipole_conservation_010_013_and_chiral_antipodal
#print axioms abel_dipole_collar_envelope_dominance
#print axioms hybridSD2TwoKDepth
#print axioms hybrid_sd2_twoK_collar_crossover_dominance

end ExactFlickerTheorem.RiemannHypothesis.Research.PvenDipoleAbelGainAndHybridCollarEngine
