module

public import PackedSmallLabels

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge

def packedPrimes (N M : ℕ) := (Finset.Ioc N (N+2*M*N)).filter Nat.Prime

def packedNear (N M x : ℕ) := ∃ p ∈ packedPrimes N M, p ∣ x

instance packedNearTest (N M x : ℕ) : Decidable (packedNear N M x) := by
  unfold packedNear
  infer_instance

theorem packed_once {N p : ℕ} (hp : N < p) (L : ℕ) :
    ((Finset.Ioc L (L+N)).filter fun x => p ∣ x).card ≤ 1 := by
  have h := packed_pulse_count L N (Nat.zero_lt_of_lt hp)
  by_contra! hbad
  linarith only [h,hp,Nat.mul_le_mul_right p hbad]

theorem packed_near_count (N L M : ℕ) :
    ((Finset.Ioc L (L+N)).filter (packedNear N M)).card ≤ (packedPrimes N M).card := by
  have hs : (Finset.Ioc L (L+N)).filter (packedNear N M) ⊆
      (packedPrimes N M).biUnion (fun p => (Finset.Ioc L (L+N)).filter (fun x => p ∣ x)) := by
    intro x hx
    obtain ⟨hx,p,hp,hd⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hx,hd⟩⟩
  refine ((Finset.card_le_card hs).trans Finset.card_biUnion_le).trans ?_
  refine le_trans (Finset.sum_le_sum (fun p hp =>
    packed_once (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1 L)) ?_
  simp

theorem packed_prime_count {N b : ℕ} (h : 2^(5*b) ≤ N) (M : ℕ) :
    ((packedPrimes N M).card:ℚ)*(1+(b:ℚ)/2) ≤ (2*M+1:ℚ)*N := by
  let D := 2^b
  have hD : D^5 ≤ N := by rw [← pow_mul,mul_comm b]; exact h
  have hd : D ≤ N := (Nat.le_self_pow (by norm_num : 5≠0) _).trans hD
  have hs : (packedPrimes N M).card ≤ sieveCoprimeCount (rungPrimes D) N (N+2*M*N) := by
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hi,fun q hq hh => ?_⟩
    obtain ⟨hj,hq⟩ := Finset.mem_filter.mp hq
    have he := (hp.eq_one_or_self_of_dvd q hh).resolve_left hq.ne_one
    exact (lt_of_le_of_lt ((Finset.mem_Icc.mp hj).2.trans hd) (Finset.mem_Ioc.mp hi).1).ne he
  refine le_trans (mul_le_mul (Nat.cast_le.mpr hs) (rung_price_octaves b) (by positivity)
    (Nat.cast_nonneg _)) ?_
  refine (harmonic_mask_price N (2*M*N) (show 0<D by unfold D; positivity)
    (Finset.Subset.refl (rungPrimes D))).trans ?_
  have hq : (D:ℚ)^5 ≤ N := by exact_mod_cast hD
  push_cast
  linarith only [hq]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
