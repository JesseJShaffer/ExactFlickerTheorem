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

private lemma nat_dvd_natAbs_iff (d : ℕ) (n : ℤ) : d ∣ n.natAbs ↔ (d : ℤ) ∣ n := by
  rcases Int.natAbs_eq n with h | h
  · conv_rhs => rw [h]
    exact Int.natCast_dvd_natCast.symm
  · conv_rhs => rw [h, dvd_neg]
    exact Int.natCast_dvd_natCast.symm

private lemma sum_range_mul_eq (D m : ℕ) (f : ℕ → ℤ) :
    ∑ r ∈ Finset.range (m * D), f r = ∑ q ∈ Finset.range m, ∑ s ∈ Finset.range D, f (q * D + s) := by
  induction m with | zero => simp | succ m ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma moebius_mask_int {W : ℕ} (hW : 1 ≤ W) (n : ℤ) :
    (if Nat.gcd n.natAbs W = 1 then (1 : ℤ) else 0) =
      ∑ d ∈ W.divisors, if (d : ℤ) ∣ n then (ArithmeticFunction.moebius d : ℤ) else 0 := by
  have hgcd_ne : Nat.gcd n.natAbs W ≠ 0 := fun h0 => Nat.ne_of_gt hW (Nat.gcd_eq_zero_iff.mp h0).2
  have hmob : (∑ d ∈ (Nat.gcd n.natAbs W).divisors, (ArithmeticFunction.moebius d : ℤ)) =
      if Nat.gcd n.natAbs W = 1 then 1 else 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd n.natAbs W)) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h; exact h
  have hdiv_eq : (Nat.gcd n.natAbs W).divisors = W.divisors.filter (fun (d : ℕ) => (d : ℤ) ∣ n) := by
    ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff, ← nat_dvd_natAbs_iff]
    exact ⟨fun ⟨⟨hdn, hdW⟩, _⟩ => ⟨⟨hdW, Nat.ne_of_gt hW⟩, hdn⟩, fun ⟨⟨hdW, _⟩, hdn⟩ => ⟨⟨hdn, hdW⟩, hgcd_ne⟩⟩
  rw [← hmob, hdiv_eq, Finset.sum_filter]

private lemma prod_one_sub_eq_moebius_sum {W : ℕ} (hsq : Squarefree W)
    (χZ : ℤ → ℤ) (h1 : χZ 1 = 1) (hmul : ∀ a b : ℤ, χZ (a * b) = χZ a * χZ b) :
    ∑ d ∈ W.divisors, (ArithmeticFunction.moebius d : ℤ) * χZ (d : ℤ) = ∏ p ∈ W.primeFactors, (1 - χZ (p : ℤ)) := by
  have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
      ∑ d ∈ (∏ p ∈ S, p).divisors, (ArithmeticFunction.moebius d : ℤ) * χZ (d : ℤ) = ∏ p ∈ S, (1 - χZ (p : ℤ)) := by
    intro S hS; induction S using Finset.induction_on with
    | empty => simp [h1]
    | @insert p T hpT ih =>
      have hp := hS p (Finset.mem_insert_self p T)
      have hT : ∀ q ∈ T, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime p (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hT q hq)).mpr (fun heq => hpT (heq ▸ hq))
      have hm_ne : (∏ q ∈ T, q) ≠ 0 := (Finset.prod_pos fun q hq => (hT q hq).pos).ne'
      have hsplit_div : ∑ d ∈ (p * ∏ q ∈ T, q).divisors, (ArithmeticFunction.moebius d : ℤ) * χZ (d : ℤ) =
          (∑ a ∈ p.divisors, (ArithmeticFunction.moebius a : ℤ) * χZ (a : ℤ)) *
            ∑ b ∈ (∏ q ∈ T, q).divisors, (ArithmeticFunction.moebius b : ℤ) * χZ (b : ℤ) := by
        rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
        refine (Finset.sum_bij (fun (ab : ℕ × ℕ) _ => ab.1 * ab.2)
          (fun ab hab => Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors (Finset.mem_product.mp hab).1)
            (Nat.dvd_of_mem_divisors (Finset.mem_product.mp hab).2), mul_ne_zero hp.ne_zero hm_ne⟩)
          (fun a₁ h₁ a₂ h₂ heq => by
            simp only [Finset.mem_product, Nat.mem_divisors] at h₁ h₂
            have ha := Nat.dvd_antisymm
              ((hcop.coprime_dvd_left h₁.1.1).coprime_dvd_right h₂.2.1 |>.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right _ _))
              ((hcop.coprime_dvd_left h₂.1.1).coprime_dvd_right h₁.2.1 |>.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right _ _))
            exact Prod.ext ha (Nat.mul_left_cancel (Nat.pos_of_ne_zero fun h0 => hp.ne_zero (zero_dvd_iff.mp (h0 ▸ h₁.1.1))) (ha ▸ heq)))
          (fun d hd => by obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hd).1
                          exact ⟨(a, b), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha, hp.ne_zero⟩, Nat.mem_divisors.mpr ⟨hb, hm_ne⟩⟩, rfl⟩)
          (fun ab hab => by
            have hcop_ab := (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors (Finset.mem_product.mp hab).1)).coprime_dvd_right
              (Nat.dvd_of_mem_divisors (Finset.mem_product.mp hab).2)
            rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_ab, Nat.cast_mul, hmul]; ring)).symm
      have hpdiv : p.divisors = {1, p} := by
        ext a; simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨ha, _⟩ => (Nat.dvd_prime hp).mp ha,
          fun h => h.elim (fun h => by subst h; exact ⟨one_dvd p, hp.ne_zero⟩) (fun h => by subst h; exact ⟨dvd_rfl, hp.ne_zero⟩)⟩
      have hp_sum : (∑ a ∈ p.divisors, (ArithmeticFunction.moebius a : ℤ) * χZ (a : ℤ)) = 1 - χZ (p : ℤ) := by
        rw [hpdiv, Finset.sum_pair hp.ne_one.symm, ArithmeticFunction.isMultiplicative_moebius.map_one,
          ArithmeticFunction.moebius_apply_prime hp]; simp [h1]; ring
      rw [Finset.prod_insert hpT, Finset.prod_insert hpT, hsplit_div, hp_sum, ih hT]
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
  exact hgen W.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp

private lemma divisor_descent_stats {D g : ℕ} (hD : 1 ≤ D) (hg_pos : 1 ≤ g) (hgD : g ∣ D)
    (χZ : ℤ → ℤ) (h_D : ℤ) (hper : ∀ x : ℤ, χZ (x + (D : ℤ)) = χZ x) (hmul : ∀ a b : ℤ, χZ (a * b) = χZ a * χZ b)
    (hzero : (∑ r ∈ Finset.range D, χZ (r : ℤ)) = 0) (hdip : (∑ r ∈ Finset.range D, (r : ℤ) * χZ (r : ℤ)) = -(D : ℤ) * h_D)
    (hg_ne0 : χZ (g : ℤ) ≠ 0) :
    let D' := D / g; 1 ≤ D' ∧ (∀ x : ℤ, χZ (x + (D' : ℤ)) = χZ x) ∧
    (∑ s ∈ Finset.range D', χZ (s : ℤ)) = 0 ∧ (∑ s ∈ Finset.range D', (s : ℤ) * χZ (s : ℤ)) = -(D' : ℤ) * h_D := by
  set D' := D / g; have hgD'_eq : g * D' = D := Nat.mul_div_cancel' hgD; have hD'_pos : 1 ≤ D' := Nat.div_pos (Nat.le_of_dvd hD hgD) hg_pos
  have hper' : ∀ x : ℤ, χZ (x + (D' : ℤ)) = χZ x := fun x => mul_left_cancel₀ hg_ne0 <| by
    rw [← hmul, show (g : ℤ) * (x + (D' : ℤ)) = (g : ℤ) * x + (D : ℤ) by rw [mul_add, ← Nat.cast_mul, hgD'_eq], hper, hmul]
  have hzero' : ∑ s ∈ Finset.range D', χZ (s : ℤ) = 0 := by
    have hsum_g : ∑ r ∈ Finset.range (g * D'), χZ (r : ℤ) = (g : ℤ) * ∑ s ∈ Finset.range D', χZ (s : ℤ) := by
      rw [sum_range_mul_eq, Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl fun s _ => by
        rw [show ((q * D' + s : ℕ) : ℤ) = (s : ℤ) + (q : ℤ) * (D' : ℤ) by push_cast; ring, periodic_add_mul_int D' χZ hper'] :
        ∀ q ∈ Finset.range g, ∑ s ∈ Finset.range D', χZ ((q * D' + s : ℕ) : ℤ) = ∑ s ∈ Finset.range D', χZ (s : ℤ)),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hgD'_eq, hzero] at hsum_g; exact (mul_eq_zero.mp hsum_g.symm).resolve_left (by positivity)
  have hdip' : ∑ s ∈ Finset.range D', (s : ℤ) * χZ (s : ℤ) = -(D' : ℤ) * h_D := by
    have h23 := anchored_waveBlock_dipole_conservation_010_013.1 D' D hD'_pos hD χZ hper' hzero' 0
    rw [Nat.lcm_eq_right ⟨g, by rw [mul_comm, hgD'_eq]⟩, show D / D' = g by rw [← hgD'_eq, Nat.mul_div_cancel g hD'_pos], zero_mul] at h23
    simp only [zero_add] at h23; apply mul_left_cancel₀ (by positivity : (g : ℤ) ≠ 0)
    have hDZ : (D : ℤ) = (g : ℤ) * (D' : ℤ) := by exact_mod_cast hgD'_eq.symm
    calc (g : ℤ) * ∑ s ∈ Finset.range D', (s : ℤ) * χZ (s : ℤ) = -(D : ℤ) * h_D := by rw [← h23, hdip]
      _ = (g : ℤ) * (-(D' : ℤ) * h_D) := by rw [hDZ]; ring
  exact ⟨hD'_pos, hper', hzero', hdip'⟩

private lemma slice_dvd_wave_int {A d : ℕ} (hdA : d ∣ A) (hd_pos : 0 < d) (t : ℤ) (g : ℤ → ℤ) :
    ∑ r ∈ Finset.range A, (if (d : ℤ) ∣ t * (A : ℤ) + (r : ℤ) then g (t * (A : ℤ) + (r : ℤ)) else 0) =
      ∑ s ∈ Finset.range (A / d), g ((d : ℤ) * (t * ((A / d : ℕ) : ℤ) + (s : ℤ))) := by
  have hAd : A = d * (A / d) := (Nat.mul_div_cancel' hdA).symm
  have hd_iff : ∀ r : ℕ, ((d : ℤ) ∣ t * (A : ℤ) + (r : ℤ)) ↔ d ∣ r := fun r => by
    rw [Int.dvd_add_right (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hdA) t), Int.natCast_dvd_natCast]
  have hfil : (Finset.range A).filter (fun (r : ℕ) => (d : ℤ) ∣ t * (A : ℤ) + (r : ℤ)) =
      (Finset.range (A / d)).image (fun (s : ℕ) => d * s) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, hd_iff]
    exact ⟨fun ⟨hr, k, hk⟩ => ⟨k, (Nat.lt_div_iff_mul_lt' hdA _).mpr (by rw [← hk]; exact hr), hk.symm⟩,
      fun ⟨s, hs, hs_eq⟩ => ⟨by rw [← hs_eq, hAd]; exact Nat.mul_lt_mul_of_pos_left hs hd_pos, s, hs_eq.symm⟩⟩
  rw [← Finset.sum_filter, hfil, Finset.sum_image (fun _ _ _ _ h => Nat.mul_left_cancel hd_pos h)]
  exact Finset.sum_congr rfl fun s _ => by
    congr 1; calc t * (A : ℤ) + ((d * s : ℕ) : ℤ) = t * ((d * (A / d) : ℕ) : ℤ) + ((d * s : ℕ) : ℤ) := by rw [← hAd]
      _ = _ := by push_cast; ring

private lemma odd_sum_zero_of_periodic_zero_dipole {A : ℕ} (hA : 1 ≤ A) (g : ℤ → ℤ)
    (hper : ∀ x : ℤ, g (x + (A : ℤ)) = g x) (hmul : ∀ a b : ℤ, g (a * b) = g a * g b)
    (hzero : ∑ r ∈ Finset.range A, g (r : ℤ) = 0) (hdip : ∑ r ∈ Finset.range A, (r : ℤ) * g (r : ℤ) = 0)
    (hodd : (∀ x : ℤ, g (-x) = -g x) ∨ g 2 = 0) :
    (∑ r ∈ (Finset.range A).filter (fun r => r % 2 = 1), g (r : ℤ)) = 0 ∧
    (∑ r ∈ (Finset.range A).filter (fun r => r % 2 = 1), (r : ℤ) * g (r : ℤ)) = 0 := by
  have hclose : (∑ r ∈ (Finset.range A).filter (fun r => ¬ r % 2 = 1), g (r : ℤ) = 0) →
      (∑ r ∈ (Finset.range A).filter (fun r => ¬ r % 2 = 1), (r : ℤ) * g (r : ℤ) = 0) →
      (∑ r ∈ (Finset.range A).filter (fun r => r % 2 = 1), g (r : ℤ)) = 0 ∧
      (∑ r ∈ (Finset.range A).filter (fun r => r % 2 = 1), (r : ℤ) * g (r : ℤ)) = 0 := fun hse hde =>
    ⟨by linarith [Finset.sum_filter_add_sum_filter_not (Finset.range A) (fun r => r % 2 = 1) (fun r => g (r : ℤ))],
     by linarith [Finset.sum_filter_add_sum_filter_not (Finset.range A) (fun r => r % 2 = 1) (fun r => (r : ℤ) * g (r : ℤ))]⟩
  by_cases hg2 : g 2 = 0
  · have he0 : ∀ r ∈ (Finset.range A).filter (fun r => ¬ r % 2 = 1), g (r : ℤ) = 0 := fun r hr => by
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero ((Nat.mod_two_eq_zero_or_one r).resolve_right (Finset.mem_filter.mp hr).2)
      rw [hk, Nat.cast_mul, show ((2 : ℕ) : ℤ) = 2 by norm_num, hmul, hg2, zero_mul]
    exact hclose (Finset.sum_eq_zero he0) (Finset.sum_eq_zero fun r hr => by rw [he0 r hr, mul_zero])
  have hneg : ∀ x : ℤ, g (-x) = -g x := hodd.resolve_right hg2
  have hg0 : g 0 = 0 := by have := hneg 0; rw [neg_zero] at this; linarith
  by_cases h2A : 2 ∣ A
  · set B := A / 2; have h2B : 2 * B = A := Nat.mul_div_cancel' h2A
    have hperB : ∀ x : ℤ, g (x + (B : ℤ)) = g x := fun x => mul_left_cancel₀ hg2 <| by
      rw [← hmul, show (2 : ℤ) * (x + (B : ℤ)) = 2 * x + (A : ℤ) by rw [mul_add, ← h2B]; push_cast; ring, hper, hmul]
    have hsum_2B : ∀ f : ℕ → ℤ, ∑ r ∈ Finset.range (2 * B), f r = ∑ s ∈ Finset.range B, f s + ∑ s ∈ Finset.range B, f (B + s) := fun f => by
      rw [sum_range_mul_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      congr 1 <;> refine Finset.sum_congr rfl fun s _ => by congr 1; ring
    have hzeroB : ∑ s ∈ Finset.range B, g (s : ℤ) = 0 := by
      have h1 := hzero; rw [← h2B, hsum_2B] at h1
      rw [Finset.sum_congr rfl (fun s _ => by rw [Nat.cast_add, add_comm, hperB] : ∀ s ∈ Finset.range B, g ((B + s : ℕ) : ℤ) = g (s : ℤ))] at h1; linarith
    have hdipB : ∑ s ∈ Finset.range B, (s : ℤ) * g (s : ℤ) = 0 := by
      have h1 := hdip; rw [← h2B, hsum_2B] at h1
      have h2 : ∑ s ∈ Finset.range B, ((B + s : ℕ) : ℤ) * g ((B + s : ℕ) : ℤ) = ∑ s ∈ Finset.range B, (s : ℤ) * g (s : ℤ) := by
        rw [Finset.sum_congr rfl (fun s _ => by rw [Nat.cast_add, show g ((B : ℤ) + (s : ℤ)) = g (s : ℤ) by rw [add_comm]; exact hperB _]; ring :
          ∀ s ∈ Finset.range B, ((B + s : ℕ) : ℤ) * g ((B + s : ℕ) : ℤ) = (B : ℤ) * g (s : ℤ) + (s : ℤ) * g (s : ℤ)), Finset.sum_add_distrib, ← Finset.mul_sum, hzeroB, mul_zero, zero_add]
      linarith
    have hev : (Finset.range A).filter (fun r => ¬ r % 2 = 1) = (Finset.range B).image (fun s => 2 * s) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      exact ⟨fun ⟨hr, hn⟩ => let h2r := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ((Nat.mod_two_eq_zero_or_one r).resolve_right hn))
        ⟨r / 2, Nat.lt_of_mul_lt_mul_left (h2r.symm ▸ h2B.symm ▸ hr), h2r⟩,
        fun ⟨s, hs, hs_eq⟩ => ⟨hs_eq ▸ h2B ▸ Nat.mul_lt_mul_of_pos_left hs (by norm_num), by rw [← hs_eq, Nat.mul_mod_right]; norm_num⟩⟩
    refine hclose (by rw [hev, Finset.sum_image (fun _ _ _ _ h => Nat.mul_left_cancel (by norm_num) h)]; simp_rw [Nat.cast_mul, show ((2 : ℕ) : ℤ) = 2 by norm_num, hmul, ← Finset.mul_sum, hzeroB, mul_zero])
      (by rw [hev, Finset.sum_image (fun _ _ _ _ h => Nat.mul_left_cancel (by norm_num) h), Finset.sum_congr rfl (fun s _ => by rw [Nat.cast_mul, show ((2 : ℕ) : ℤ) = 2 by norm_num, hmul]; ring :
        ∀ s ∈ Finset.range B, ((2 * s : ℕ) : ℤ) * g ((2 * s : ℕ) : ℤ) = 2 * g 2 * ((s : ℤ) * g (s : ℤ))), ← Finset.mul_sum, hdipB, mul_zero])
  · set B := A / 2
    have hA_mod : A % 2 = 1 := (Nat.mod_two_eq_zero_or_one A).resolve_left (fun h => h2A (Nat.dvd_of_mod_eq_zero h))
    have hA_eq : A = 2 * B + 1 := by conv_lhs => rw [← Nat.div_add_mod A 2, hA_mod]
    set S_half := ∑ k ∈ Finset.Icc 1 B, g (k : ℤ)
    have hsp_B : Finset.range A = Finset.range (B + 1) ∪ Finset.Ico (B + 1) A := by
      ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      exact ⟨fun hr => (lt_or_ge r (B + 1)).imp id (fun h => ⟨h, hr⟩), fun h => h.elim (fun h => lt_of_lt_of_le h (by linarith)) (fun h => h.2)⟩
    have hdj_B : Disjoint (Finset.range (B + 1)) (Finset.Ico (B + 1) A) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => Nat.not_le_of_gt (Finset.mem_range.mp h1) (Finset.mem_Ico.mp h2).1
    have h0B : Finset.range (B + 1) = insert 0 (Finset.Icc 1 B) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      exact ⟨fun hr => (Nat.eq_zero_or_pos r).imp id (fun h => ⟨h, Nat.lt_succ_iff.mp hr⟩),
        fun h => h.elim (fun h0 => h0 ▸ Nat.succ_pos B) (fun ⟨_, hrB⟩ => Nat.lt_succ_of_le hrB)⟩
    have hev_set : (Finset.range A).filter (fun s => ¬ s % 2 = 1) = (Finset.range (B + 1)).image (fun r => 2 * r) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      exact ⟨fun ⟨hs, hn⟩ => let h2s := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ((Nat.mod_two_eq_zero_or_one s).resolve_right hn))
        ⟨s / 2, by linarith, h2s⟩, fun ⟨r, hr, hr_eq⟩ => ⟨by linarith, by rw [← hr_eq, Nat.mul_mod_right]; norm_num⟩⟩
    have hShalf_zero : S_half = 0 := by
      have hod_set : (Finset.range A).filter (fun s => s % 2 = 1) = (Finset.Ico (B + 1) A).image (fun r => 2 * r - A) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Ico]
        refine ⟨fun ⟨hs, hs2⟩ => ?_, fun ⟨r, ⟨hr1, hr2⟩, hr_eq⟩ => ?_⟩
        · have h2s : 2 * (s / 2) + 1 = s := by conv_rhs => rw [← Nat.div_add_mod s 2, hs2]
          refine ⟨s / 2 + B + 1, ⟨by linarith, by linarith⟩, ?_⟩
          have : 2 * (s / 2 + B + 1) = A + s := by linarith
          rw [this, Nat.add_sub_cancel_left]
        · have hAr : A ≤ 2 * r := by linarith
          have hmod_eq : ((2 * r - A) + A) % 2 = 0 := by rw [Nat.sub_add_cancel hAr, Nat.mul_mod_right]
          rw [Nat.add_mod, hA_mod] at hmod_eq
          refine ⟨hr_eq ▸ Nat.sub_lt_left_of_lt_add hAr (by linarith), ?_⟩
          rw [← hr_eq]; rcases Nat.mod_two_eq_zero_or_one (2 * r - A) with h0 | h1
          · rw [h0] at hmod_eq; norm_num at hmod_eq
          · exact h1
      have htot := (Finset.sum_filter_add_sum_filter_not (Finset.range A) (fun s => s % 2 = 1) (fun s => (s : ℤ) * g (s : ℤ))).symm
      rw [hod_set, hev_set, Finset.sum_image (fun x hx y hy h => by
          simp only [Finset.mem_coe, Finset.mem_Ico] at hx hy
          have h2eq : 2 * x = 2 * y := by rw [← Nat.sub_add_cancel (by linarith [hx.1] : A ≤ 2 * x), h, Nat.sub_add_cancel (by linarith [hy.1] : A ≤ 2 * y)]
          linarith), Finset.sum_image (fun _ _ _ _ h => Nat.mul_left_cancel (by norm_num) h)] at htot
      have h1 : ∑ r ∈ Finset.range (B + 1), ((2 * r : ℕ) : ℤ) * g ((2 * r : ℕ) : ℤ) = 2 * g 2 * ∑ r ∈ Finset.range (B + 1), (r : ℤ) * g (r : ℤ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by rw [Nat.cast_mul, show ((2 : ℕ) : ℤ) = 2 by norm_num, hmul]; ring
      have h2 : ∑ r ∈ Finset.Ico (B + 1) A, ((2 * r - A : ℕ) : ℤ) * g ((2 * r - A : ℕ) : ℤ) =
          2 * g 2 * ∑ r ∈ Finset.Ico (B + 1) A, (r : ℤ) * g (r : ℤ) - (A : ℤ) * g 2 * ∑ r ∈ Finset.Ico (B + 1) A, g (r : ℤ) := by
        rw [Finset.sum_congr rfl (fun r hr => by
          have hAr : A ≤ 2 * r := by linarith [(Finset.mem_Ico.mp hr).1]
          have hg2r : g ((2 * r - A : ℕ) : ℤ) = g 2 * g (r : ℤ) := by
            rw [Nat.cast_sub hAr, Nat.cast_mul, show ((2 : ℕ) : ℤ) = 2 by norm_num, show 2 * (r : ℤ) - (A : ℤ) = 2 * (r : ℤ) + (-1 : ℤ) * (A : ℤ) by ring, periodic_add_mul_int A g hper, hmul]
          rw [hg2r, Nat.cast_sub hAr]; push_cast; ring : ∀ r ∈ Finset.Ico (B + 1) A, ((2 * r - A : ℕ) : ℤ) * g ((2 * r - A : ℕ) : ℤ) = 2 * g 2 * ((r : ℤ) * g (r : ℤ)) - (A : ℤ) * g 2 * g (r : ℤ)),
          Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hico_sum : ∑ r ∈ Finset.Ico (B + 1) A, g (r : ℤ) = -S_half := by
        have hz := hzero; rw [hsp_B, Finset.sum_union hdj_B, h0B, Finset.sum_insert (by simp), Nat.cast_zero, hg0, zero_add] at hz; linarith
      have hsp_dip := hdip; rw [hsp_B, Finset.sum_union hdj_B] at hsp_dip
      have hmul_zero : ((A : ℤ) * g 2) * S_half = 0 := by
        rw [hdip, h1, h2, hico_sum] at htot
        have hfac : 2 * g 2 * (∑ r ∈ Finset.Ico (B + 1) A, (r : ℤ) * g (r : ℤ)) + 2 * g 2 * (∑ r ∈ Finset.range (B + 1), (r : ℤ) * g (r : ℤ)) =
            2 * g 2 * (∑ r ∈ Finset.range (B + 1), (r : ℤ) * g (r : ℤ) + ∑ r ∈ Finset.Ico (B + 1) A, (r : ℤ) * g (r : ℤ)) := by ring
        rw [hsp_dip, mul_zero] at hfac; linarith [show (A : ℤ) * g 2 * (-S_half) = -(((A : ℤ) * g 2) * S_half) by ring]
      exact (mul_eq_zero.mp hmul_zero).resolve_left (mul_ne_zero (by positivity) hg2)
    have hse : ∑ r ∈ (Finset.range A).filter (fun r => ¬ r % 2 = 1), g (r : ℤ) = 0 := by
      rw [hev_set, Finset.sum_image (fun _ _ _ _ h => Nat.mul_left_cancel (by norm_num) h)]
      simp_rw [Nat.cast_mul, show ((2 : ℕ) : ℤ) = 2 by norm_num, hmul]
      rw [← Finset.mul_sum, h0B, Finset.sum_insert (by simp), Nat.cast_zero, hg0, zero_add, show (∑ x ∈ Finset.Icc 1 B, g (x : ℤ)) = S_half from rfl, hShalf_zero, mul_zero]
    have hodd_pair : ∑ r ∈ (Finset.range A).filter (fun r => r % 2 = 1), (r : ℤ) * g (r : ℤ) = ∑ r ∈ (Finset.range A).filter (fun r => ¬ r % 2 = 1), (r : ℤ) * g (r : ℤ) := by
      have hod_bij : (Finset.range A).filter (fun s => s % 2 = 1) = (Finset.Icc 1 B).image (fun k => A - 2 * k) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
        refine ⟨fun ⟨hs, hs2⟩ => ?_, fun ⟨k, ⟨hk1, hkB⟩, hk_eq⟩ => ?_⟩
        · have h2s : 2 * (s / 2) + 1 = s := by conv_rhs => rw [← Nat.div_add_mod s 2, hs2]
          have hsB : s / 2 < B := by linarith
          refine ⟨B - s / 2, ⟨Nat.sub_pos_of_lt hsB, Nat.sub_le B _⟩, ?_⟩
          have hmul_sub : 2 * (B - s / 2) + 2 * (s / 2) = 2 * B := by
            rw [Nat.mul_sub_left_distrib]; exact Nat.sub_add_cancel (by linarith)
          have h2k : A = s + 2 * (B - s / 2) := by linarith [h2s, hA_eq, hmul_sub]
          exact Nat.sub_eq_of_eq_add h2k
        · have hkA : 2 * k ≤ A := by linarith
          have hmod_eq : ((A - 2 * k) + 2 * k) % 2 = 1 := by rw [Nat.sub_add_cancel hkA]; exact hA_mod
          rw [Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod] at hmod_eq
          exact ⟨hk_eq ▸ Nat.sub_lt (by linarith) (by linarith), hk_eq ▸ hmod_eq⟩
      have hev_bij : (Finset.range A).filter (fun s => ¬ s % 2 = 1) = insert 0 ((Finset.Icc 1 B).image (fun k => 2 * k)) := by rw [hev_set, h0B, Finset.image_insert, mul_zero]
      rw [hod_bij, hev_bij, Finset.sum_insert (by simp only [Finset.mem_image, Finset.mem_Icc]; rintro ⟨k, ⟨hk1, _⟩, hk0⟩; linarith), Nat.cast_zero, hg0, mul_zero, zero_add,
        Finset.sum_image (fun x hx y hy h => by
          simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy
          have h1 : (A - 2 * x) + 2 * x = (A - 2 * y) + 2 * y := by rw [Nat.sub_add_cancel (by linarith [hx.2] : 2 * x ≤ A), Nat.sub_add_cancel (by linarith [hy.2] : 2 * y ≤ A)]
          rw [h] at h1; linarith),
        Finset.sum_image (fun _ _ _ _ h => Nat.mul_left_cancel (by norm_num) h),
        Finset.sum_congr rfl (fun k hk => by
          have hkA : 2 * k ≤ A := by linarith [(Finset.mem_Icc.mp hk).2]
          have hgk : g ((A - 2 * k : ℕ) : ℤ) = -(g 2 * g (k : ℤ)) := by
            rw [Nat.cast_sub hkA, show (A : ℤ) - ((2 * k : ℕ) : ℤ) = -(2 * k : ℤ) + 1 * (A : ℤ) by push_cast; ring, periodic_add_mul_int A g hper, hneg, hmul (2 : ℤ) (k : ℤ)]
          rw [hgk, Nat.cast_sub hkA, Nat.cast_mul, show ((2 : ℕ) : ℤ) = 2 by norm_num, hmul (2 : ℤ) (k : ℤ)]; ring :
          ∀ k ∈ Finset.Icc 1 B, ((A - 2 * k : ℕ) : ℤ) * g ((A - 2 * k : ℕ) : ℤ) = -(A : ℤ) * g 2 * g (k : ℤ) + ((2 * k : ℕ) : ℤ) * g ((2 * k : ℕ) : ℤ)),
        Finset.sum_add_distrib, ← Finset.mul_sum, show (∑ x ∈ Finset.Icc 1 B, g (x : ℤ)) = S_half from rfl, hShalf_zero, mul_zero, zero_add]
    exact hclose hse (by linarith [Finset.sum_filter_add_sum_filter_not (Finset.range A) (fun r => r % 2 = 1) (fun r => (r : ℤ) * g (r : ℤ))])

private lemma pvenWheel_dipole_multiplicative_core {D W : ℕ} (hD : 1 ≤ D) (hW : 1 ≤ W) (hsq : Squarefree W)
    (χZ : ℤ → ℤ) (h_D : ℤ) (hper : ∀ x : ℤ, χZ (x + (D : ℤ)) = χZ x)
    (hmul : ∀ a b : ℤ, χZ (a * b) = χZ a * χZ b) (h1 : χZ 1 = 1)
    (hzero : (∑ r ∈ Finset.range D, χZ (r : ℤ)) = 0) (hW0 : (∑ r ∈ Finset.Ico 1 D, (r : ℤ) * χZ (r : ℤ)) = -(D : ℤ) * h_D) :
    let χZ_W : ℤ → ℤ := fun n => if Nat.gcd n.natAbs W = 1 then χZ n else 0; let A := Nat.lcm D W
    (∀ t : ℤ, (∑ r ∈ Finset.range A, χZ_W (t * (A : ℤ) + (r : ℤ))) = 0 ∧
      (∑ r ∈ Finset.range A, (t * (A : ℤ) + (r : ℤ)) * χZ_W (t * (A : ℤ) + (r : ℤ))) = -((A : ℤ) * h_D) * ∏ p ∈ W.primeFactors, (1 - χZ (p : ℤ))) ∧
    ((∃ p ∈ W.primeFactors, χZ (p : ℤ) = 1) → ∀ t : ℤ,
      let D_W_plus := ∑ r ∈ (Finset.range A).filter (fun (r : ℕ) => (t * (A : ℤ) + (r : ℤ)) % 4 = 1), (t * (A : ℤ) + (r : ℤ)) * χZ_W (t * (A : ℤ) + (r : ℤ))
      let D_W_minus := ∑ r ∈ (Finset.range A).filter (fun (r : ℕ) => (t * (A : ℤ) + (r : ℤ)) % 4 = 3), (t * (A : ℤ) + (r : ℤ)) * χZ_W (t * (A : ℤ) + (r : ℤ))
      (∑ r ∈ Finset.range A, (t * (A : ℤ) + (r : ℤ)) * χZ_W (t * (A : ℤ) + (r : ℤ))) = 0 ∧
      (((∀ x : ℤ, χZ (-x) = -χZ x) ∨ χZ 2 = 0) → D_W_plus + D_W_minus = 0 ∧ D_W_plus = -D_W_minus)) := by
  intro χZ_W A; have hA_pos : 1 ≤ A := Nat.succ_le_of_lt (Nat.lcm_pos hD hW)
  have hdip : (∑ r ∈ Finset.range D, (r : ℤ) * χZ (r : ℤ)) = -(D : ℤ) * h_D := by
    have hrng : Finset.range D = insert 0 (Finset.Ico 1 D) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      exact ⟨fun hr => (Nat.eq_zero_or_pos r).imp id (fun h => ⟨h, hr⟩), fun h => h.elim (fun h0 => h0 ▸ hD) (fun h => h.2)⟩
    rw [hrng, Finset.sum_insert (by simp), Nat.cast_zero, zero_mul, zero_add]; exact hW0
  have hslice_all : ∀ (f : ℤ → ℤ) (t : ℤ), ∑ r ∈ Finset.range A, f (t * (A : ℤ) + (r : ℤ)) * χZ_W (t * (A : ℤ) + (r : ℤ)) =
      ∑ d ∈ W.divisors, (ArithmeticFunction.moebius d : ℤ) *
        ∑ s ∈ Finset.range (A / d), f ((d : ℤ) * (t * ((A / d : ℕ) : ℤ) + (s : ℤ))) * χZ ((d : ℤ) * (t * ((A / d : ℕ) : ℤ) + (s : ℤ))) := fun f t => by
    have h1_sum : ∑ r ∈ Finset.range A, f (t * (A : ℤ) + (r : ℤ)) * χZ_W (t * (A : ℤ) + (r : ℤ)) =
        ∑ r ∈ Finset.range A, ∑ d ∈ W.divisors, (if (d : ℤ) ∣ t * (A : ℤ) + (r : ℤ) then
          (ArithmeticFunction.moebius d : ℤ) * (f (t * (A : ℤ) + (r : ℤ)) * χZ (t * (A : ℤ) + (r : ℤ))) else 0) :=
      Finset.sum_congr rfl fun r _ => by
        dsimp only [χZ_W]; rw [show (if Nat.gcd (t * (A : ℤ) + (r : ℤ)).natAbs W = 1 then χZ (t * (A : ℤ) + (r : ℤ)) else 0) =
          (if Nat.gcd (t * (A : ℤ) + (r : ℤ)).natAbs W = 1 then (1 : ℤ) else 0) * χZ (t * (A : ℤ) + (r : ℤ)) by split_ifs <;> ring,
          moebius_mask_int hW, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
    rw [h1_sum, Finset.sum_comm]; refine Finset.sum_congr rfl fun d hd => ?_
    rw [← slice_dvd_wave_int (dvd_trans (Nat.dvd_of_mem_divisors hd) (Nat.dvd_lcm_right D W)) (Nat.pos_of_mem_divisors hd) t (fun z => f z * χZ z), Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
  have hd_step : ∀ {d : ℕ}, d ∈ W.divisors → ∀ t : ℤ,
      (∑ s ∈ Finset.range (A / d), χZ ((d : ℤ) * (t * ((A / d : ℕ) : ℤ) + (s : ℤ))) = 0) ∧
      (∑ s ∈ Finset.range (A / d), ((d : ℤ) * (t * ((A / d : ℕ) : ℤ) + (s : ℤ))) * χZ ((d : ℤ) * (t * ((A / d : ℕ) : ℤ) + (s : ℤ))) = -((A : ℤ) * h_D) * χZ (d : ℤ)) := fun {d} hd t => by
    have hd_pos := Nat.pos_of_mem_divisors hd; have hdW := Nat.dvd_of_mem_divisors hd; have hdA : d ∣ A := dvd_trans hdW (Nat.dvd_lcm_right D W)
    set g := Nat.gcd D d; have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left d hD
    by_cases hg0 : χZ (g : ℤ) = 0
    · obtain ⟨k, hk⟩ := Nat.gcd_dvd_right D d; have hd0 : χZ (d : ℤ) = 0 := by rw [hk, Nat.cast_mul, hmul, hg0, zero_mul]
      exact ⟨Finset.sum_eq_zero fun s _ => by rw [hmul, hd0, zero_mul], by rw [Finset.sum_eq_zero fun s _ => by rw [hmul, hd0, zero_mul, mul_zero], hd0, mul_zero]⟩
    · obtain ⟨hD'_pos, hper', hzero', hdip'⟩ := divisor_descent_stats hD hg_pos (Nat.gcd_dvd_left D d) χZ h_D hper hmul hzero hdip hg0
      set D' := D / g
      have hD'_dvd_m : D' ∣ A / d := by
        have hlcm_dvd : Nat.lcm D d ∣ A := Nat.lcm_dvd (Nat.dvd_lcm_left D W) (hdW.trans (Nat.dvd_lcm_right D W))
        have h1 : D' * d = Nat.lcm D d := Nat.eq_of_mul_eq_mul_right hg_pos <| by rw [Nat.lcm_mul_gcd D d, show (D' * d) * g = (D / g * g) * d by ring, Nat.div_mul_cancel (Nat.gcd_dvd_left D d)]
        rw [← h1] at hlcm_dvd; rcases hlcm_dvd with ⟨q, hq⟩; exact ⟨q, Nat.eq_of_mul_eq_mul_left hd_pos (by rw [Nat.mul_div_cancel' hdA, hq]; ring)⟩
      rcases hD'_dvd_m with ⟨q, hq⟩; have hm_pos : 1 ≤ A / d := Nat.div_pos (Nat.le_of_dvd hA_pos hdA) hd_pos
      have hz_inner : ∑ s ∈ Finset.range (A / d), χZ ((d : ℤ) * (t * ((A / d : ℕ) : ℤ) + (s : ℤ))) = 0 := by
        simp_rw [hmul (d : ℤ) _, ← Finset.mul_sum, hq, show (D' * q : ℕ) = q * D' by ring, sum_range_mul_eq]
        rw [Finset.sum_eq_zero (fun j _ => by
          rw [Finset.sum_congr rfl (fun s _ => by rw [show t * ((q * D' : ℕ) : ℤ) + ((j * D' + s : ℕ) : ℤ) = (s : ℤ) + (t * (q : ℤ) + (j : ℤ)) * (D' : ℤ) by push_cast; ring, periodic_add_mul_int D' χZ hper'] :
            ∀ s ∈ Finset.range D', χZ (t * ((q * D' : ℕ) : ℤ) + ((j * D' + s : ℕ) : ℤ)) = χZ (s : ℤ)), hzero']), mul_zero]
      have hW0_D' : ∑ s ∈ Finset.Ico 1 D', (s : ℤ) * χZ (s : ℤ) = -(D' : ℤ) * h_D := by
        have hrng' : Finset.range D' = insert 0 (Finset.Ico 1 D') := by
          ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          exact ⟨fun hr => (Nat.eq_zero_or_pos r).imp id (fun h => ⟨h, hr⟩), fun h => h.elim (fun h0 => h0 ▸ hD'_pos) (fun h => h.2)⟩
        rw [hrng', Finset.sum_insert (by simp), Nat.cast_zero, zero_mul, zero_add] at hdip'; exact hdip'
      have h23 := anchored_waveBlock_dipole_conservation_010_013.2.1 D' (A / d) hD'_pos hm_pos χZ h_D hper' hzero' hW0_D' t
      rw [Nat.lcm_eq_right ⟨q, hq⟩] at h23
      have hdiv' : ((A / d / D' : ℕ) : ℤ) * (D' : ℤ) = ((A / d : ℕ) : ℤ) := by exact_mod_cast Nat.div_mul_cancel ⟨q, hq⟩
      have hdAZ : (d : ℤ) * ((A / d : ℕ) : ℤ) = (A : ℤ) := by exact_mod_cast Nat.mul_div_cancel' hdA
      have hdip_inner : ∑ s ∈ Finset.range (A / d), ((d : ℤ) * (t * ((A / d : ℕ) : ℤ) + (s : ℤ))) * χZ ((d : ℤ) * (t * ((A / d : ℕ) : ℤ) + (s : ℤ))) = -((A : ℤ) * h_D) * χZ (d : ℤ) := by
        have hfac : ∑ s ∈ Finset.range (A / d), ((d : ℤ) * (t * ((A / d : ℕ) : ℤ) + (s : ℤ))) * χZ ((d : ℤ) * (t * ((A / d : ℕ) : ℤ) + (s : ℤ))) =
            (d : ℤ) * χZ (d : ℤ) * ∑ s ∈ Finset.range (A / d), (t * ((A / d : ℕ) : ℤ) + (s : ℤ)) * χZ (t * ((A / d : ℕ) : ℤ) + (s : ℤ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by rw [hmul (d : ℤ) _]; ring
        rw [hfac, h23, show -((A / d / D' : ℕ) : ℤ) * (D' : ℤ) * h_D = -(((A / d / D' : ℕ) : ℤ) * (D' : ℤ)) * h_D by ring, hdiv']
        calc (d : ℤ) * χZ (d : ℤ) * (-((A / d : ℕ) : ℤ) * h_D) = -(((d : ℤ) * ((A / d : ℕ) : ℤ)) * h_D) * χZ (d : ℤ) := by ring
          _ = -((A : ℤ) * h_D) * χZ (d : ℤ) := by rw [hdAZ]
      exact ⟨hz_inner, hdip_inner⟩
  have hpart1 : ∀ t : ℤ, (∑ r ∈ Finset.range A, χZ_W (t * (A : ℤ) + (r : ℤ))) = 0 ∧
      (∑ r ∈ Finset.range A, (t * (A : ℤ) + (r : ℤ)) * χZ_W (t * (A : ℤ) + (r : ℤ))) = -((A : ℤ) * h_D) * ∏ p ∈ W.primeFactors, (1 - χZ (p : ℤ)) := fun t =>
    ⟨by have h := hslice_all (fun _ => 1) t; simp only [one_mul] at h; rw [h]; exact Finset.sum_eq_zero fun d hd => by rw [(hd_step hd t).1, mul_zero],
     by rw [hslice_all (fun z => z) t, Finset.sum_congr rfl (fun d hd => by rw [(hd_step hd t).2]; ring :
          ∀ d ∈ W.divisors, (ArithmeticFunction.moebius d : ℤ) * ∑ s ∈ Finset.range (A / d),
            ((d : ℤ) * (t * ((A / d : ℕ) : ℤ) + (s : ℤ))) * χZ ((d : ℤ) * (t * ((A / d : ℕ) : ℤ) + (s : ℤ))) = -((A : ℤ) * h_D) * ((ArithmeticFunction.moebius d : ℤ) * χZ (d : ℤ))),
          ← Finset.mul_sum, prod_one_sub_eq_moebius_sum hsq χZ h1 hmul]⟩
  refine ⟨hpart1, ?_⟩; rintro ⟨p, hpW, hp1⟩ t
  refine ⟨by rw [(hpart1 t).2, Finset.prod_eq_zero hpW (by rw [hp1, sub_self]), mul_zero], fun hodd => ?_⟩
  have hper_W : ∀ x : ℤ, χZ_W (x + (A : ℤ)) = χZ_W x := fun x => by
    dsimp only [χZ_W]
    have hperA : χZ (x + (A : ℤ)) = χZ x := by
      rcases Nat.dvd_lcm_left D W with ⟨k, hk⟩
      rw [show x + (A : ℤ) = x + (k : ℤ) * (D : ℤ) by rw [show A = k * D by rw [mul_comm]; exact hk]; push_cast; ring, periodic_add_mul_int D χZ hper]
    have hgcd_eq : Nat.gcd (x + (A : ℤ)).natAbs W = Nat.gcd x.natAbs W := Nat.dvd_antisymm
      (Nat.dvd_gcd ((nat_dvd_natAbs_iff _ _).mpr ((Int.dvd_add_left (Int.natCast_dvd_natCast.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.dvd_lcm_right D W)))).mp ((nat_dvd_natAbs_iff _ _).mp (Nat.gcd_dvd_left _ _)))) (Nat.gcd_dvd_right _ _))
      (Nat.dvd_gcd ((nat_dvd_natAbs_iff _ _).mpr (dvd_add ((nat_dvd_natAbs_iff _ _).mp (Nat.gcd_dvd_left _ _)) (Int.natCast_dvd_natCast.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.dvd_lcm_right D W))))) (Nat.gcd_dvd_right _ _))
    simp only [hgcd_eq, hperA]
  have hmul_W : ∀ a b : ℤ, χZ_W (a * b) = χZ_W a * χZ_W b := fun a b => by
    dsimp only [χZ_W]; rw [Int.natAbs_mul]; simp only [← Nat.coprime_iff_gcd_eq_one, Nat.coprime_mul_iff_left]; split_ifs <;> simp_all
  have hodd_W : (∀ x : ℤ, χZ_W (-x) = -χZ_W x) ∨ χZ_W 2 = 0 := hodd.elim
    (fun hn => Or.inl fun x => by dsimp only [χZ_W]; rw [Int.natAbs_neg]; split_ifs with h <;> [exact hn x; ring])
    (fun h2z => Or.inr (by dsimp only [χZ_W]; split_ifs <;> [exact h2z; rfl]))
  have hzero0 := (hpart1 0).1; simp only [zero_mul, zero_add] at hzero0
  have hdip0 : ∑ r ∈ Finset.range A, (r : ℤ) * χZ_W (r : ℤ) = 0 := by
    have h0 := (hpart1 0).2; simp only [zero_mul, zero_add] at h0; rw [h0, Finset.prod_eq_zero hpW (by rw [hp1, sub_self]), mul_zero]
  obtain ⟨hS_odd, hD_odd⟩ := odd_sum_zero_of_periodic_zero_dipole hA_pos χZ_W hper_W hmul_W hzero0 hdip0 hodd_W
  have hS_even : ∑ r ∈ (Finset.range A).filter (fun r => r % 2 = 0), χZ_W (r : ℤ) = 0 := by
    have hsp := Finset.sum_filter_add_sum_filter_not (Finset.range A) (fun r => r % 2 = 1) (fun r => χZ_W (r : ℤ))
    rw [show (Finset.range A).filter (fun r => ¬ r % 2 = 1) = (Finset.range A).filter (fun r => r % 2 = 0) by
      ext r; simp only [Finset.mem_filter]; exact and_congr_right fun _ => by rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [h], hS_odd, zero_add] at hsp; linarith
  have hD_even : ∑ r ∈ (Finset.range A).filter (fun r => r % 2 = 0), (r : ℤ) * χZ_W (r : ℤ) = 0 := by
    have hsp := Finset.sum_filter_add_sum_filter_not (Finset.range A) (fun r => r % 2 = 1) (fun r => (r : ℤ) * χZ_W (r : ℤ))
    rw [show (Finset.range A).filter (fun r => ¬ r % 2 = 1) = (Finset.range A).filter (fun r => r % 2 = 0) by
      ext r; simp only [Finset.mem_filter]; exact and_congr_right fun _ => by rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [h], hD_odd, zero_add] at hsp; linarith
  have hmod4_disj : Disjoint ((Finset.range A).filter (fun (r : ℕ) => (t * (A : ℤ) + (r : ℤ)) % 4 = 1)) ((Finset.range A).filter (fun (r : ℕ) => (t * (A : ℤ) + (r : ℤ)) % 4 = 3)) := by
    rw [Finset.disjoint_left]; intro r h1c h3c; simp only [Finset.mem_filter] at h1c h3c; linarith
  have hmod4_union : (Finset.range A).filter (fun (r : ℕ) => (t * (A : ℤ) + (r : ℤ)) % 4 = 1) ∪ (Finset.range A).filter (fun (r : ℕ) => (t * (A : ℤ) + (r : ℤ)) % 4 = 3) =
      (Finset.range A).filter (fun (r : ℕ) => (t * (A : ℤ) + (r : ℤ)) % 2 = 1) := by
    ext r; simp only [Finset.mem_union, Finset.mem_filter]
    have h2_of_4 : ∀ z : ℤ, z % 2 = (z % 4) % 2 := fun z => by conv_lhs => rw [← Int.emod_add_mul_ediv z 4, show z % 4 + 4 * (z / 4) = z % 4 + 2 * (2 * (z / 4)) by ring, Int.add_mul_emod_self_left]
    refine ⟨fun h => h.elim (fun ⟨hr, hc⟩ => ⟨hr, by rw [h2_of_4, hc]; norm_num⟩) (fun ⟨hr, hc⟩ => ⟨hr, by rw [h2_of_4, hc]; norm_num⟩), fun ⟨hr, h2c⟩ => ?_⟩
    set z := t * (A : ℤ) + (r : ℤ)
    have hnat : ((z % 4).toNat : ℤ) = z % 4 := Int.toNat_of_nonneg (Int.emod_nonneg z (by norm_num))
    have hnat_lt : (z % 4).toNat < 4 := by linarith [Int.emod_lt_of_pos z (by norm_num : (0 : ℤ) < 4)]
    have hcases : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by
      match hval : (z % 4).toNat with
      | 0 => exact Or.inl (by linarith) | 1 => exact Or.inr (Or.inl (by linarith))
      | 2 => exact Or.inr (Or.inr (Or.inl (by linarith))) | 3 => exact Or.inr (Or.inr (Or.inr (by linarith)))
      | k + 4 => exact absurd (hval ▸ hnat_lt) (by linarith)
    rcases hcases with h | h | h | h
    · exact False.elim (by have := h2_of_4 z; rw [h, h2c] at this; norm_num at this)
    · exact Or.inl ⟨hr, h⟩
    · exact False.elim (by have := h2_of_4 z; rw [h, h2c] at this; norm_num at this)
    · exact Or.inr ⟨hr, h⟩
  have hsum_split : ∀ (P : ℕ → Prop) [DecidablePred P],
      (∑ r ∈ (Finset.range A).filter P, χZ_W (r : ℤ) = 0) → (∑ r ∈ (Finset.range A).filter P, (r : ℤ) * χZ_W (r : ℤ) = 0) →
      ∑ r ∈ (Finset.range A).filter P, (t * (A : ℤ) + (r : ℤ)) * χZ_W (t * (A : ℤ) + (r : ℤ)) = 0 := fun P _ hS hD_f => by
    rw [Finset.sum_congr rfl (fun r _ => by rw [add_comm (t * (A : ℤ)), periodic_add_mul_int A χZ_W hper_W]; ring :
      ∀ r ∈ (Finset.range A).filter P, (t * (A : ℤ) + (r : ℤ)) * χZ_W (t * (A : ℤ) + (r : ℤ)) = t * (A : ℤ) * χZ_W (r : ℤ) + (r : ℤ) * χZ_W (r : ℤ)),
      Finset.sum_add_distrib, ← Finset.mul_sum, hS, hD_f, mul_zero, zero_add]
  have hsum_odd_t : ∑ r ∈ (Finset.range A).filter (fun (r : ℕ) => (t * (A : ℤ) + (r : ℤ)) % 2 = 1), (t * (A : ℤ) + (r : ℤ)) * χZ_W (t * (A : ℤ) + (r : ℤ)) = 0 := by
    have hadd_mod : ∀ (a : ℤ) (r : ℕ), (a + (r : ℤ)) % 2 = (a % 2 + ((r % 2 : ℕ) : ℤ)) % 2 := fun a r => by
      have hda := Int.emod_add_mul_ediv a 2; have hdr : (r : ℤ) = ((r % 2 : ℕ) : ℤ) + 2 * (r / 2 : ℕ) := by exact_mod_cast (Nat.mod_add_div r 2).symm
      conv_lhs => rw [← hda, hdr, show a % 2 + 2 * (a / 2) + (((r % 2 : ℕ) : ℤ) + 2 * (r / 2 : ℕ)) = (a % 2 + ((r % 2 : ℕ) : ℤ)) + (a / 2 + (r / 2 : ℕ)) * 2 by ring, Int.add_mul_emod_self_right]
    have hnat2 : (((t * (A : ℤ)) % 2).toNat : ℤ) = (t * (A : ℤ)) % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
    have hnat2_lt : ((t * (A : ℤ)) % 2).toNat < 2 := by linarith [Int.emod_lt_of_pos (t * (A : ℤ)) (by norm_num : (0 : ℤ) < 2)]
    have ht_cases : (t * (A : ℤ)) % 2 = 0 ∨ (t * (A : ℤ)) % 2 = 1 := by
      match hval : ((t * (A : ℤ)) % 2).toNat with
      | 0 => exact Or.inl (by linarith) | 1 => exact Or.inr (by linarith) | k + 2 => exact absurd (hval ▸ hnat2_lt) (by linarith)
    rcases ht_cases with ht0 | ht1
    · rw [show (Finset.range A).filter (fun (r : ℕ) => (t * (A : ℤ) + (r : ℤ)) % 2 = 1) = (Finset.range A).filter (fun r => r % 2 = 1) from
        Finset.filter_congr fun r _ => by rw [hadd_mod, ht0, zero_add]; rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [h]]; exact hsum_split _ hS_odd hD_odd
    · rw [show (Finset.range A).filter (fun (r : ℕ) => (t * (A : ℤ) + (r : ℤ)) % 2 = 1) = (Finset.range A).filter (fun r => r % 2 = 0) from
        Finset.filter_congr fun r _ => by rw [hadd_mod, ht1]; rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [h]]; exact hsum_split _ hS_even hD_even
  have hsum_pm : (∑ r ∈ (Finset.range A).filter (fun (r : ℕ) => (t * (A : ℤ) + (r : ℤ)) % 4 = 1), (t * (A : ℤ) + (r : ℤ)) * χZ_W (t * (A : ℤ) + (r : ℤ))) +
      (∑ r ∈ (Finset.range A).filter (fun (r : ℕ) => (t * (A : ℤ) + (r : ℤ)) % 4 = 3), (t * (A : ℤ) + (r : ℤ)) * χZ_W (t * (A : ℤ) + (r : ℤ))) = 0 := by
    rw [← Finset.sum_union hmod4_disj, hmod4_union]; exact hsum_odd_t
  exact ⟨hsum_pm, eq_neg_of_add_eq_zero_left hsum_pm⟩

private lemma pvenFilteredDipole_eq_int (P : ℕ → Prop) [DecidablePred P] (A W : ℕ) (χZ : ℤ → ℤ) (t : ℕ) :
    ∑ r ∈ (Finset.range A).filter P, (((t * A + r : ℕ) : ℤ) * pvenWheelMask W (t * A + r) * χZ ((t * A + r : ℕ) : ℤ)) =
      ∑ r ∈ (Finset.range A).filter P, ((t : ℤ) * (A : ℤ) + (r : ℤ)) *
        (if Nat.gcd ((t : ℤ) * (A : ℤ) + (r : ℤ)).natAbs W = 1 then χZ ((t : ℤ) * (A : ℤ) + (r : ℤ)) else 0) := by
  refine Finset.sum_congr rfl fun r _ => ?_
  have hnat : ((t * A + r : ℕ) : ℤ) = (t : ℤ) * (A : ℤ) + (r : ℤ) := by push_cast; ring
  have habs : ((t : ℤ) * (A : ℤ) + (r : ℤ)).natAbs = t * A + r := by rw [← hnat, Int.natAbs_natCast]
  unfold pvenWheelMask; rw [hnat, habs]
  by_cases hc : Nat.gcd (t * A + r) W = 1
  · simp [Nat.coprime_iff_gcd_eq_one, hc]
  · simp [hc]

private lemma pvenMod4Filter_eq_int (c : ℕ) (cZ : ℤ) (hc : (c : ℤ) = cZ) (A t : ℕ) :
    (Finset.range A).filter (fun (r : ℕ) => (t * A + r) % 4 = c) =
      (Finset.range A).filter (fun (r : ℕ) => ((t : ℤ) * (A : ℤ) + (r : ℤ)) % 4 = cZ) :=
  Finset.filter_congr fun r _ => by
    have hnat : ((t * A + r : ℕ) : ℤ) = (t : ℤ) * (A : ℤ) + (r : ℤ) := by push_cast; ring
    have h4 : (4 : ℤ) = ((4 : ℕ) : ℤ) := rfl
    rw [← hnat, h4, ← Int.natCast_emod, ← hc]
    exact Nat.cast_inj.symm

/-- **Pven-Wheel `#010`/`#013` Non-Coprime `ℤ`-Wave Dipole Conservation & Chiral Antipodal Cancellation (`GRH61b.1`):** -/
public theorem pven_wheel_dipole_conservation_010_013_and_chiral_antipodal :
    (∀ (W n : ℕ), 1 ≤ W →
      pvenWheelMask W n = ∑ d ∈ W.divisors, if d ∣ n then (ArithmeticFunction.moebius d : ℤ) else 0) ∧
    (∀ (D W : ℕ), 1 ≤ D → 1 ≤ W → Squarefree W → ∀ (χZ : ℤ → ℤ) (h_D : ℤ),
      (∀ x : ℤ, χZ (x + (D : ℤ)) = χZ x) → (∀ a b : ℤ, χZ (a * b) = χZ a * χZ b) → χZ 1 = 1 →
      (∑ r ∈ Finset.range D, χZ (r : ℤ)) = 0 → (∑ r ∈ Finset.Ico 1 D, (r : ℤ) * χZ (r : ℤ)) = -(D : ℤ) * h_D →
      let χZ_W : ℤ → ℤ := fun n => if Nat.gcd n.natAbs W = 1 then χZ n else 0; let A := Nat.lcm D W
      (∀ t : ℤ, (∑ r ∈ Finset.range A, χZ_W (t * (A : ℤ) + (r : ℤ))) = 0 ∧
        (∑ r ∈ Finset.range A, (t * (A : ℤ) + (r : ℤ)) * χZ_W (t * (A : ℤ) + (r : ℤ))) = -((A : ℤ) * h_D) * ∏ p ∈ W.primeFactors, (1 - χZ (p : ℤ))) ∧
      (∀ t : ℕ, pvenMaskedDipoleSum A W χZ t = -((A : ℤ) * h_D) * ∏ p ∈ W.primeFactors, (1 - χZ (p : ℤ)))) ∧
    ((∀ (A W : ℕ) (χZ : ℤ → ℤ) (t : ℕ),
        pvenMaskedDipoleSum A W χZ t = pvenDipoleChiralPlus A W χZ t +
          ∑ r ∈ (Finset.range A).filter (fun r => (t * A + r) % 4 ≠ 1),
            (((t * A + r : ℕ) : ℤ) * pvenWheelMask W (t * A + r) * χZ ((t * A + r : ℕ) : ℤ))) ∧
      (∀ (A W : ℕ), 2 ∣ W → ∀ (χZ : ℤ → ℤ) (t : ℕ),
        pvenMaskedDipoleSum A W χZ t = pvenDipoleChiralPlus A W χZ t + pvenDipoleChiralMinus A W χZ t) ∧
      (∀ (D W : ℕ), 1 ≤ D → 1 ≤ W → Squarefree W → ∀ (χZ : ℤ → ℤ) (h_D : ℤ),
        (∀ x : ℤ, χZ (x + (D : ℤ)) = χZ x) → (∀ a b : ℤ, χZ (a * b) = χZ a * χZ b) → χZ 1 = 1 →
        (∑ r ∈ Finset.range D, χZ (r : ℤ)) = 0 → (∑ r ∈ Finset.Ico 1 D, (r : ℤ) * χZ (r : ℤ)) = -(D : ℤ) * h_D →
        (∃ p ∈ W.primeFactors, χZ (p : ℤ) = 1) →
        let χZ_W : ℤ → ℤ := fun n => if Nat.gcd n.natAbs W = 1 then χZ n else 0; let A := Nat.lcm D W
        (∀ t : ℕ, pvenMaskedDipoleSum A W χZ t = 0 ∧ (2 ∣ W → pvenDipoleChiralPlus A W χZ t = -pvenDipoleChiralMinus A W χZ t)) ∧
        (((∀ x : ℤ, χZ (-x) = -χZ x) ∨ χZ 2 = 0) → ∀ t : ℤ,
          let D_W_plus := ∑ r ∈ (Finset.range A).filter (fun (r : ℕ) => (t * (A : ℤ) + (r : ℤ)) % 4 = 1), (t * (A : ℤ) + (r : ℤ)) * χZ_W (t * (A : ℤ) + (r : ℤ))
          let D_W_minus := ∑ r ∈ (Finset.range A).filter (fun (r : ℕ) => (t * (A : ℤ) + (r : ℤ)) % 4 = 3), (t * (A : ℤ) + (r : ℤ)) * χZ_W (t * (A : ℤ) + (r : ℤ))
          (∑ r ∈ Finset.range A, (t * (A : ℤ) + (r : ℤ)) * χZ_W (t * (A : ℤ) + (r : ℤ))) = 0 ∧ D_W_plus + D_W_minus = 0 ∧ D_W_plus = -D_W_minus) ∧
        (((∀ x : ℤ, χZ (-x) = -χZ x) ∨ χZ 2 = 0) → ∀ t : ℕ,
          pvenDipoleChiralPlus A W χZ t + pvenDipoleChiralMinus A W χZ t = 0 ∧ pvenDipoleChiralPlus A W χZ t = -pvenDipoleChiralMinus A W χZ t))) ∧
    (∀ {D W : ℕ}, 2 ≤ D → 1 ≤ W → Squarefree W → ∀ {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (h_D : ℤ),
      χ.Odd → IsRealCharLift D χ χZ → (∑ r ∈ Finset.Ico 1 D, (r : ℤ) * χZ (r : ℤ)) = -(D : ℤ) * h_D →
      let χZ_W : ℤ → ℤ := fun n => if Nat.gcd n.natAbs W = 1 then χZ n else 0; let A := Nat.lcm D W
      (∀ t : ℤ, (∑ r ∈ Finset.range A, χZ_W (t * (A : ℤ) + (r : ℤ))) = 0 ∧
        (∑ r ∈ Finset.range A, (t * (A : ℤ) + (r : ℤ)) * χZ_W (t * (A : ℤ) + (r : ℤ))) = -((A : ℤ) * h_D) * ∏ p ∈ W.primeFactors, (1 - χZ (p : ℤ))) ∧
      (∀ t : ℕ, (∑ r ∈ Finset.range A, pvenWheelMask W (t * A + r) * χZ ((t * A + r : ℕ) : ℤ) = 0) ∧
        pvenMaskedDipoleSum A W χZ t = -((A : ℤ) * h_D) * ∏ p ∈ W.primeFactors, (1 - χZ (p : ℤ))) ∧
      ((∃ p ∈ W.primeFactors, χZ (p : ℤ) = 1) → ∀ t : ℕ,
        pvenMaskedDipoleSum A W χZ t = 0 ∧ pvenDipoleChiralPlus A W χZ t = -pvenDipoleChiralMinus A W χZ t)) := by
  have hmask : ∀ (W n : ℕ), 1 ≤ W → pvenWheelMask W n = ∑ d ∈ W.divisors, if d ∣ n then (ArithmeticFunction.moebius d : ℤ) else 0 := fun W n hW => by
    have h := moebius_mask_int hW (n : ℤ); rw [Int.natAbs_natCast] at h
    have hite : pvenWheelMask W n = if Nat.gcd n W = 1 then (1 : ℤ) else 0 := by
      unfold pvenWheelMask
      by_cases hc : Nat.gcd n W = 1
      · simp [hc]
      · simp [hc]
    rw [hite, h]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : d ∣ n
    · simp [Int.natCast_dvd_natCast, hd]
    · simp [Int.natCast_dvd_natCast, hd]
  have hchiral1 : ∀ (A W : ℕ) (χZ : ℤ → ℤ) (t : ℕ),
      pvenMaskedDipoleSum A W χZ t = pvenDipoleChiralPlus A W χZ t +
        ∑ r ∈ (Finset.range A).filter (fun r => (t * A + r) % 4 ≠ 1), (((t * A + r : ℕ) : ℤ) * pvenWheelMask W (t * A + r) * χZ ((t * A + r : ℕ) : ℤ)) := fun A W χZ t => by
    unfold pvenMaskedDipoleSum pvenDipoleChiralPlus; exact (Finset.sum_filter_add_sum_filter_not (Finset.range A) (fun r => (t * A + r) % 4 = 1) _).symm
  have hchiral2 : ∀ (A W : ℕ), 2 ∣ W → ∀ (χZ : ℤ → ℤ) (t : ℕ),
      pvenMaskedDipoleSum A W χZ t = pvenDipoleChiralPlus A W χZ t + pvenDipoleChiralMinus A W χZ t := by
    intro A W h2W χZ t; rw [hchiral1 A W χZ t]; congr 1; unfold pvenDipoleChiralMinus
    have hsub : (Finset.range A).filter (fun r => (t * A + r) % 4 = 3) ⊆ (Finset.range A).filter (fun r => (t * A + r) % 4 ≠ 1) := fun r hr => by
      simp only [Finset.mem_filter] at hr ⊢; exact ⟨hr.1, fun h => by rw [hr.2] at h; exact absurd h (by norm_num)⟩
    rw [← Finset.sum_subset hsub]; intro r hr hnot; simp only [Finset.mem_filter] at hr hnot
    have h2n : 2 ∣ t * A + r := by
      have hlt4 : (t * A + r) % 4 < 4 := Nat.mod_lt _ (by norm_num); rw [← Nat.div_add_mod (t * A + r) 4]
      match hm : (t * A + r) % 4 with
      | 0 => exact dvd_add (dvd_mul_of_dvd_left ⟨2, rfl⟩ _) (dvd_zero _) | 1 => exact absurd hm hr.2
      | 2 => exact dvd_add (dvd_mul_of_dvd_left ⟨2, rfl⟩ _) dvd_rfl | 3 => exact absurd hm (fun h => hnot ⟨hr.1, h⟩)
      | k + 4 => exact absurd (hm ▸ hlt4) (by linarith)
    have hncop : ¬ Nat.Coprime (t * A + r) W := fun hcop => absurd (Nat.le_of_dvd one_pos (hcop ▸ Nat.dvd_gcd h2n h2W)) (by norm_num)
    simp [pvenWheelMask, hncop]
  have hsum_nat_eq : ∀ (A W : ℕ) (χZ : ℤ → ℤ) (t : ℕ),
      pvenMaskedDipoleSum A W χZ t = ∑ r ∈ Finset.range A, ((t : ℤ) * (A : ℤ) + (r : ℤ)) *
        (if Nat.gcd ((t : ℤ) * (A : ℤ) + (r : ℤ)).natAbs W = 1 then χZ ((t : ℤ) * (A : ℤ) + (r : ℤ)) else 0) := fun A W χZ t => by
    unfold pvenMaskedDipoleSum
    simpa only [Finset.filter_true] using pvenFilteredDipole_eq_int (fun _ => True) A W χZ t
  have hpm_nat_eq : ∀ (A W : ℕ) (χZ : ℤ → ℤ) (t : ℕ),
      pvenDipoleChiralPlus A W χZ t = ∑ r ∈ (Finset.range A).filter (fun (r : ℕ) => ((t : ℤ) * (A : ℤ) + (r : ℤ)) % 4 = 1),
        ((t : ℤ) * (A : ℤ) + (r : ℤ)) * (if Nat.gcd ((t : ℤ) * (A : ℤ) + (r : ℤ)).natAbs W = 1 then χZ ((t : ℤ) * (A : ℤ) + (r : ℤ)) else 0) ∧
      pvenDipoleChiralMinus A W χZ t = ∑ r ∈ (Finset.range A).filter (fun (r : ℕ) => ((t : ℤ) * (A : ℤ) + (r : ℤ)) % 4 = 3),
        ((t : ℤ) * (A : ℤ) + (r : ℤ)) * (if Nat.gcd ((t : ℤ) * (A : ℤ) + (r : ℤ)).natAbs W = 1 then χZ ((t : ℤ) * (A : ℤ) + (r : ℤ)) else 0) := fun A W χZ t =>
    ⟨by unfold pvenDipoleChiralPlus; rw [pvenFilteredDipole_eq_int, pvenMod4Filter_eq_int 1 1 rfl],
     by unfold pvenDipoleChiralMinus; rw [pvenFilteredDipole_eq_int, pvenMod4Filter_eq_int 3 3 rfl]⟩
  refine ⟨hmask, ?_, ⟨hchiral1, hchiral2, ?_⟩, ?_⟩
  · intro D W hD hW hsq χZ h_D hper hmul h1 hzero hW0
    have hcore := pvenWheel_dipole_multiplicative_core hD hW hsq χZ h_D hper hmul h1 hzero hW0
    exact ⟨hcore.1, fun t => by rw [hsum_nat_eq]; exact (hcore.1 (t : ℤ)).2⟩
  · intro D W hD hW hsq χZ h_D hper hmul h1 hzero hW0 ⟨p, hpW, hp1⟩
    have hcore := pvenWheel_dipole_multiplicative_core hD hW hsq χZ h_D hper hmul h1 hzero hW0
    refine ⟨fun t => ?_, fun hodd t => ⟨(hcore.2 ⟨p, hpW, hp1⟩ t).1, (hcore.2 ⟨p, hpW, hp1⟩ t).2 hodd⟩, fun hodd t => ?_⟩
    · have hzero_dip : pvenMaskedDipoleSum (Nat.lcm D W) W χZ t = 0 := by
        rw [hsum_nat_eq, (hcore.1 (t : ℤ)).2, Finset.prod_eq_zero hpW (by rw [hp1, sub_self]), mul_zero]
      exact ⟨hzero_dip, fun h2W => by have hsum := hchiral2 (Nat.lcm D W) W h2W χZ t; linarith⟩
    · have hc2 := (hcore.2 ⟨p, hpW, hp1⟩ (t : ℤ)).2 hodd
      rw [← (hpm_nat_eq _ _ _ _).1, ← (hpm_nat_eq _ _ _ _).2] at hc2; exact hc2
  · intro D W hD2 hW hsq χ χZ h_D hodd hlift hW0
    have hprops := isRealCharLift_props hD2 hlift; have h22 := anchored_waveBlock_dipole_conservation_010_013.2.2 hD2 hodd hlift
    have hmulZ : ∀ a b : ℤ, χZ (a * b) = χZ a * χZ b := fun a b =>
      Int.cast_injective (α := ℂ) (by rw [Int.cast_mul, hlift.1, hlift.1, hlift.1, Int.cast_mul, map_mul])
    have hcore := pvenWheel_dipole_multiplicative_core (le_trans (by norm_num) hD2) hW hsq χZ h_D h22.1 hmulZ hprops.2.1 h22.2 hW0
    refine ⟨hcore.1, fun t => ⟨?_, by rw [hsum_nat_eq]; exact (hcore.1 (t : ℤ)).2⟩, fun ⟨p, hpW, hp1⟩ t => ?_⟩
    · refine (Finset.sum_congr rfl fun r _ => ?_).trans (hcore.1 (t : ℤ)).1
      have hnat : ((t * Nat.lcm D W + r : ℕ) : ℤ) = (t : ℤ) * (Nat.lcm D W : ℤ) + (r : ℤ) := by push_cast; ring
      have habs : ((t : ℤ) * (D.lcm W : ℤ) + (r : ℤ)).natAbs = t * D.lcm W + r := by
        rw [← hnat, Int.natAbs_natCast]
      unfold pvenWheelMask; dsimp only; rw [habs]
      by_cases hc : Nat.gcd (t * D.lcm W + r) W = 1
      · simp only [Nat.coprime_iff_gcd_eq_one, hc, ↓reduceIte, one_mul]
        rw [← hnat]
      · simp only [hc, ↓reduceIte, zero_mul]
    · have hzero_dip : pvenMaskedDipoleSum (Nat.lcm D W) W χZ t = 0 := by
        rw [hsum_nat_eq, (hcore.1 (t : ℤ)).2, Finset.prod_eq_zero hpW (by rw [hp1, sub_self]), mul_zero]
      have hpm := (hcore.2 ⟨p, hpW, hp1⟩ (t : ℤ)).2 (Or.inl (hprops.2.2.2.2.1 hodd))
      rw [← (hpm_nat_eq _ _ _ _).1, ← (hpm_nat_eq _ _ _ _).2] at hpm; exact ⟨hzero_dip, hpm.2⟩

-- ============================================================================
-- SECTION 2: ABEL DIPOLE COLLAR ENVELOPE DOMINANCE (`k_abel ≤ k_div`)
-- ============================================================================

private lemma nat_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, mul_two]
    exact Nat.add_lt_add_of_lt_of_le ih Nat.one_le_two_pow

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

private lemma four_pow_lt_iff_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (4 : ℕ) < y ^ (4 : ℕ) ↔ x < y :=
  ⟨fun hpow => by
    by_contra! hle
    have h2 : y ^ 2 ≤ x ^ 2 := by nlinarith
    have h4 : (y ^ 2) ^ 2 ≤ (x ^ 2) ^ 2 := by nlinarith [sq_nonneg y]
    linarith [show x ^ (4 : ℕ) = (x ^ 2) ^ 2 by ring, show y ^ (4 : ℕ) = (y ^ 2) ^ 2 by ring],
   fun hxy => by
    have h2 : x ^ 2 < y ^ 2 := by nlinarith [sq_nonneg x]
    have h4 : (x ^ 2) ^ 2 < (y ^ 2) ^ 2 := by nlinarith [sq_nonneg x]
    linarith [show x ^ (4 : ℕ) = (x ^ 2) ^ 2 by ring, show y ^ (4 : ℕ) = (y ^ 2) ^ 2 by ring]⟩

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
      psiAdaptive (3 / (8 * Real.log 2)) < 0) ∧
    (∀ {A_2k M_2k A_SD2 M_SD2 L D : ℝ},
      0 < A_2k → 0 < M_2k → 0 < A_SD2 → 0 < M_SD2 → 0 < L → 0 < D →
      let K_2k := A_2k * D ^ (1 / 4 : ℝ) / L
      let K_SD2 := A_SD2 * D ^ (3 / 4 : ℝ) / L
      let R_2k := M_2k * K_2k
      let R_SD2 := M_SD2 * K_SD2
      let D_star := ((A_2k * M_2k) ^ 2 / (A_SD2 * M_SD2 * L)) ^ (4 : ℕ)
      (R_SD2 < R_2k ^ 2 ↔ D < D_star) ∧
      (R_2k ^ 2 < R_SD2 ↔ D_star < D) ∧
      (R_SD2 = R_2k ^ 2 ↔ D = D_star) ∧
      (∀ k_2k : ℕ, D < D_star → R_2k < (2 : ℝ) ^ k_2k → R_SD2 < (4 : ℝ) ^ k_2k) ∧
      (∀ k_SD2 : ℕ, D_star < D → R_SD2 < (4 : ℝ) ^ k_SD2 → R_2k < (2 : ℝ) ^ k_SD2)) := by
  refine ⟨fun hA2k hM2k hASD hMSD hL hD => hybrid_crossover_iff hA2k hM2k hASD hMSD hL hD,
    fun k_SD2 k_2k => ⟨Nat.min_le_left k_SD2 k_2k, Nat.min_le_right k_SD2 k_2k⟩,
    fun {A_2k M_2k A_SD2 M_SD2 L D} k_2k hA2k hM2k hASD hMSD hL hD hle hlt => ?_,
    fun k_SD2 k_2k D P_split hD2 hP2 χZ hχ habs hdesert h wD L1 hh hwD hL1 hL1_eq hSD2 h2k v hv => ?_, ?_,
    fun {A_2k M_2k A_SD2 M_SD2 L D} hA2k hM2k hASD hMSD hL hD => ?_⟩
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
  · dsimp only
    have hD14_pos : 0 < D ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hD _
    have hD12_sq : (D ^ (1 / 4 : ℝ)) ^ 2 = D ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hD.le]; norm_num
    have hD34_eq : D ^ (3 / 4 : ℝ) = D ^ (1 / 2 : ℝ) * D ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hD]; norm_num
    have hLHS_eq : M_SD2 * (A_SD2 * D ^ (3 / 4 : ℝ) / L) =
        (A_SD2 * M_SD2 * L * D ^ (1 / 4 : ℝ)) * (D ^ (1 / 2 : ℝ) / L ^ 2) := by
      rw [hD34_eq]; field_simp [hL.ne']
    have hRHS_eq : (M_2k * (A_2k * D ^ (1 / 4 : ℝ) / L)) ^ 2 =
        ((A_2k * M_2k) ^ 2) * (D ^ (1 / 2 : ℝ) / L ^ 2) := by
      rw [mul_pow, div_pow, mul_pow, hD12_sq]; ring
    have hfac_pos : 0 < D ^ (1 / 2 : ℝ) / L ^ 2 := by positivity
    have hden_pos : 0 < A_SD2 * M_SD2 * L := by positivity
    have hmul_fac : ∀ a b : ℝ,
        a * (D ^ (1 / 2 : ℝ) / L ^ 2) < b * (D ^ (1 / 2 : ℝ) / L ^ 2) ↔ a < b := fun a b =>
      ⟨fun h => lt_of_mul_lt_mul_right h hfac_pos.le, fun h => mul_lt_mul_of_pos_right h hfac_pos⟩
    have hlt : M_SD2 * (A_SD2 * D ^ (3 / 4 : ℝ) / L) < (M_2k * (A_2k * D ^ (1 / 4 : ℝ) / L)) ^ 2 ↔
        D < ((A_2k * M_2k) ^ 2 / (A_SD2 * M_SD2 * L)) ^ (4 : ℕ) := by
      rw [hLHS_eq, hRHS_eq, hmul_fac, mul_comm (A_SD2 * M_SD2 * L), ← lt_div_iff₀ hden_pos,
        ← four_pow_lt_iff_nonneg hD14_pos.le (by positivity), rpow_one_fourth_pow_four hD.le]
    have hgt : (M_2k * (A_2k * D ^ (1 / 4 : ℝ) / L)) ^ 2 < M_SD2 * (A_SD2 * D ^ (3 / 4 : ℝ) / L) ↔
        ((A_2k * M_2k) ^ 2 / (A_SD2 * M_SD2 * L)) ^ (4 : ℕ) < D := by
      rw [hLHS_eq, hRHS_eq, hmul_fac, mul_comm (A_SD2 * M_SD2 * L), ← div_lt_iff₀ hden_pos,
        ← four_pow_lt_iff_nonneg (by positivity) hD14_pos.le, rpow_one_fourth_pow_four hD.le]
    have heq : M_SD2 * (A_SD2 * D ^ (3 / 4 : ℝ) / L) = (M_2k * (A_2k * D ^ (1 / 4 : ℝ) / L)) ^ 2 ↔
        D = ((A_2k * M_2k) ^ 2 / (A_SD2 * M_SD2 * L)) ^ (4 : ℕ) :=
      ⟨fun h => by linarith [hlt.not.mp (by linarith), hgt.not.mp (by linarith)],
       fun h => by linarith [hlt.mp.mt (by linarith), hgt.mp.mt (by linarith)]⟩
    refine ⟨hlt, hgt, heq, fun k_2k hltD hR2k => ?_, fun k_SD2 hgtD hRSD => ?_⟩
    · have h4eq : ((2 : ℝ) ^ k_2k) ^ 2 = (4 : ℝ) ^ k_2k := by
        rw [← pow_mul, mul_comm k_2k 2, pow_mul]; norm_num
      have hsq : (M_2k * (A_2k * D ^ (1 / 4 : ℝ) / L)) ^ 2 < ((2 : ℝ) ^ k_2k) ^ 2 :=
        pow_lt_pow_left₀ hR2k (by positivity) (by norm_num : 2 ≠ 0)
      linarith [hlt.mpr hltD, h4eq]
    · have h4eq : ((2 : ℝ) ^ k_SD2) ^ 2 = (4 : ℝ) ^ k_SD2 := by
        rw [← pow_mul, mul_comm k_SD2 2, pow_mul]; norm_num
      have hsq : (M_2k * (A_2k * D ^ (1 / 4 : ℝ) / L)) ^ 2 < ((2 : ℝ) ^ k_SD2) ^ 2 := by
        linarith [hgt.mpr hgtD, h4eq]
      nlinarith [show 0 ≤ M_2k * (A_2k * D ^ (1 / 4 : ℝ) / L) by positivity,
        show (0 : ℝ) < (2 : ℝ) ^ k_SD2 by positivity]

end

end ExactFlickerTheorem.RiemannHypothesis.Research.PvenDipoleAbelGainAndHybridCollarEngine
