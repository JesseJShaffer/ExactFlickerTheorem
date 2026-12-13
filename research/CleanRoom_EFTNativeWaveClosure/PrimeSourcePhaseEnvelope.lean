module

public import NearSourcePhaseEnvelope
public import NearSquarePhaseCarry

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open Goldbach.Research.PairedContinuation.LegendreDoubleLargeCofactorAndFirstStrikeBridge
open Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge

@[expose] public section

def primeSourceClip (a b : ℕ) : Finset ℕ :=
  (Finset.Ioc a b).filter Nat.Prime

def waveSourceBandDebit (W q K L U a b : ℕ) : ℕ :=
  ∑ p ∈ (waveCofactorSources W q U).filter (fun p => a < p ∧ p ≤ b),
    (waveCofactorCell W K (L + 1) U p).card

/-- Keep the complete prime predicate on the source coordinate. The
divisor weights are applied only on its clipped cofactor coordinate. -/
def primeSourcePhaseEnvelope (L U a b : ℕ) (S : Finset ℕ) (lam : Finset ℕ → ℚ) : ℚ :=
  ∑ p ∈ primeSourceClip a b, ∑ u ∈ Finset.Ioc (L / p) (U / p), divisorEnvelope S lam u

theorem wave_source_band_debit_le_prime_envelope {W q K L U a b : ℕ}
    (S : Finset ℕ) (lam : Finset ℕ → ℚ) (h0 : lam ∅ = 1)
    (hS : ∀ s ∈ S, s.Prime ∧ s ≤ K ∧ s ≤ a) :
    (waveSourceBandDebit W q K L U a b : ℚ) ≤ primeSourcePhaseEnvelope L U a b S lam := by
  unfold waveSourceBandDebit primeSourcePhaseEnvelope
  rw [Nat.cast_sum]
  let P := (waveCofactorSources W q U).filter (fun p => a < p ∧ p ≤ b)
  have hsub : P ⊆ primeSourceClip a b := by
    intro p hp
    obtain ⟨hb, ha, hpb⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨ha, hpb⟩, (Finset.mem_filter.mp hb).2.1⟩
  have hnon (u : ℕ) : 0 ≤ divisorEnvelope S lam u := by
    unfold divisorEnvelope
    exact sq_nonneg _
  calc
    _ ≤ ∑ p ∈ P, ∑ u ∈ Finset.Ioc (L / p) (U / p), divisorEnvelope S lam u := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpB, ha, _⟩ := Finset.mem_filter.mp hp
      have hpr := (Finset.mem_filter.mp hpB).2.1
      calc
        _ = ∑ _u ∈ waveCofactorCell W K (L + 1) U p, (1 : ℚ) := by simp
        _ ≤ ∑ u ∈ waveCofactorCell W K (L + 1) U p, divisorEnvelope S lam u := by
          apply Finset.sum_le_sum
          intro u hu
          have hclear := (wave_near_source_clears_support S hS hpr ha hu).2
          simpa only [divisorEnvelope, ite_eq_left hclear] using selbergSq_indicator_le S lam h0 u
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (wave_cofactor_cell_subset_physical_clip hpr.pos) (fun u _ _ => hnon u)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => Finset.sum_nonneg (fun u _ => hnon u))

def primeSourceLiftedCount (L U a b d : ℕ) : ℕ :=
  ∑ p ∈ primeSourceClip a b, (U / (p * d) - L / (p * d))

theorem prime_source_strike_count {L U a b d : ℕ} (hLU : L ≤ U) (hd : 0 < d) :
    (∑ p ∈ primeSourceClip a b, ∑ u ∈ Finset.Ioc (L / p) (U / p),
      if d ∣ u then (1 : ℚ) else 0) = (primeSourceLiftedCount L U a b d : ℚ) := by
  unfold primeSourceLiftedCount
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_boole, source_cofactor_strike_count L U p d hLU (Finset.mem_filter.mp hp).2.pos hd]

theorem prime_source_phase_envelope_expansion (L U a b : ℕ) (S : Finset ℕ)
    (lam : Finset ℕ → ℚ) (hLU : L ≤ U) (hpr : ∀ s ∈ S, s.Prime) :
    primeSourcePhaseEnvelope L U a b S lam =
      ∑ t ∈ S.powerset, ∑ v ∈ S.powerset, lam t * lam v *
        (primeSourceLiftedCount L U a b (∏ s ∈ t ∪ v, s) : ℚ) := by
  unfold primeSourcePhaseEnvelope
  simp_rw [divisorEnvelope, selbergSq_sum_sq_eq_union S hpr lam]
  have phase_swap (p : ℕ) :
      (∑ u ∈ Finset.Ioc (L / p) (U / p), ∑ t ∈ S.powerset, ∑ v ∈ S.powerset,
        lam t * lam v * (if (∏ s ∈ t ∪ v, s) ∣ u then (1 : ℚ) else 0)) =
      ∑ t ∈ S.powerset, ∑ v ∈ S.powerset, ∑ u ∈ Finset.Ioc (L / p) (U / p),
        lam t * lam v * (if (∏ s ∈ t ∪ v, s) ∣ u then (1 : ℚ) else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  simp_rw [phase_swap]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  have hd : 0 < ∏ s ∈ t ∪ v, s := Finset.prod_pos fun s hs =>
    (hpr s ((Finset.mem_union.mp hs).elim (fun h => (Finset.mem_powerset.mp ht) h)
      (fun h => (Finset.mem_powerset.mp hv) h))).pos
  rw [← prime_source_strike_count hLU hd, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum ..).symm)

def primeSourceReciprocalMass (a b : ℕ) : ℚ :=
  ∑ p ∈ primeSourceClip a b, 1 / (p : ℚ)

def primeSourceModulusCarry (L H a b d : ℕ) : ℚ :=
  ∑ p ∈ primeSourceClip a b,
    (((L % (p * d) : ℕ) : ℚ) - ((L + H) % (p * d) : ℕ)) / ((p : ℚ) * d)

/-- The same physical endpoint pair supplies the mean and the signed
carry. Each union modulus retains its own denominator. -/
theorem prime_source_lifted_count_signed (L H a b : ℕ) {d : ℕ} (hd : 0 < d) :
    (primeSourceLiftedCount L (L + H) a b d : ℚ) =
      (H : ℚ) / d * primeSourceReciprocalMass a b + primeSourceModulusCarry L H a b d := by
  unfold primeSourceLiftedCount primeSourceReciprocalMass primeSourceModulusCarry
  rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hpd : 0 < p * d := Nat.mul_pos (Finset.mem_filter.mp hp).2.pos hd
  have hpQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
  have hdQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hphase := quotient_window_signed_phase L H (p * d)
  have hq : (((p * d : ℕ) : ℚ)) * (((L + H) / (p * d) : ℕ) : ℚ) -
      (((p * d : ℕ) : ℚ)) * ((L / (p * d) : ℕ) : ℚ) - H =
        ((L % (p * d) : ℕ) : ℚ) - ((L + H) % (p * d) : ℕ) := by exact_mod_cast hphase
  rw [Nat.cast_mul] at hq
  rw [Nat.cast_sub (Nat.div_le_div_right (Nat.le_add_right L H))]
  have hden : (0 : ℚ) < (p : ℚ) * d := mul_pos hpQ hdQ
  have hform : (H : ℚ) / d * (1 / (p : ℚ)) = (H : ℚ) / ((p : ℚ) * d) := by ring
  rw [hform, ← add_div, eq_div_iff hden.ne']
  linarith

theorem prime_source_phase_envelope_centered (L H a b : ℕ) (S : Finset ℕ)
    (lam : Finset ℕ → ℚ) (hpr : ∀ p ∈ S, p.Prime) :
    primeSourcePhaseEnvelope L (L + H) a b S lam =
      (H : ℚ) * primeSourceReciprocalMass a b * selbergQuadForm S.powerset lam +
        ∑ t ∈ S.powerset, ∑ v ∈ S.powerset, lam t * lam v *
          primeSourceModulusCarry L H a b (∏ s ∈ t ∪ v, s) := by
  rw [prime_source_phase_envelope_expansion _ _ _ _ _ _ (Nat.le_add_right L H) hpr]
  unfold selbergQuadForm
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  have hd : 0 < ∏ s ∈ t ∪ v, s := Finset.prod_pos fun s hs =>
    (hpr s ((Finset.mem_union.mp hs).elim (fun h => (Finset.mem_powerset.mp ht) h)
      (fun h => (Finset.mem_powerset.mp hv) h))).pos
  rw [prime_source_lifted_count_signed L H a b hd, Nat.cast_prod]
  ring

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
