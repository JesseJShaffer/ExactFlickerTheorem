module

public import MatchedOuter

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge

def matchedMask (D p x : ℕ) := p*p ∣ x ∧ ∀ r ∈ rungPrimes D \ {p}, ¬ r ∣ x

instance matchedMaskTest (D p x : ℕ) : Decidable (matchedMask D p x) := by
  unfold matchedMask
  infer_instance

def matchedPower (D x : ℕ) : ℚ :=
  ∑ p ∈ rungPrimes (2^32), if matchedMask D p x then slotH p else 0

theorem matched_power_pos (D x : ℕ) : 0 ≤ matchedPower D x := by
  have hp (p : ℕ) : 0 ≤ slotH p := Finset.sum_nonneg fun _ _ => by positivity
  exact Finset.sum_nonneg fun p _ => by split; exact hp p; exact le_rfl

/-- Dropping only the owner from the clear mask costs a factor at most two. -/
theorem matched_punctured {a : ℕ} (ha : 1350000 ≤ a) (p : ℕ) :
    337500 ≤ rungPrice (2^a) (rungPrimes (2^a) \ {p}) := by
  let D := (2:ℕ)^a
  have he := rung_price_split (Finset.Subset.refl (rungPrimes D)) {p}
  have hh := rung_price_binary (Finset.inter_subset_left (s₂:={p}) (s₁:=rungPrimes D))
  have hi : (rungPrimes D ∩ {p}).card ≤ 1 :=
    Finset.card_le_one.mpr (fun _ h _ k => (Finset.mem_singleton.mp
      (Finset.mem_inter.mp h).2).trans (Finset.mem_singleton.mp (Finset.mem_inter.mp k).2).symm)
  have hv := hh.trans (pow_le_pow_right₀ (by norm_num) hi)
  rw [pow_one] at hv
  have hd : 0 < D := by unfold D; positivity
  have hb := (rung_price_octaves a).trans (he.trans
    (mul_le_mul_of_nonneg_left hv (rung_price_pos hd _).le))
  have hc : (1350000:ℚ) ≤ a := by exact_mod_cast ha
  unfold D at hb
  linarith only [hc,hb]

theorem matched_mask_image {p : ℕ} (hp : 0 < p) (N L D : ℕ) :
    ((Finset.Ioc L (L+N)).filter (matchedMask D p)).card ≤
      sieveCoprimeCount (rungPrimes D \ {p}) (L/(p*p)) ((L+N)/(p*p)) := by
  have hp2 := Nat.mul_pos hp hp
  refine Finset.card_le_card_of_injOn (fun x => x/(p*p)) ?_ ?_
  · intro x hx
    obtain ⟨hi,hd,hc⟩ := Finset.mem_filter.mp hx
    have he := Finset.mem_Ioc.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨(Nat.div_lt_iff_lt_mul hp2).mpr (by rw [Nat.div_mul_cancel hd]; exact he.1),
        Nat.div_le_div_right he.2⟩,?_⟩
    intro r hr h
    exact hc r hr ((h.trans (dvd_mul_right _ (p*p))).trans (Nat.div_mul_cancel hd).dvd)
  intro x hx y hy h
  change x/(p*p)=y/(p*p) at h
  exact (Nat.div_mul_cancel (Finset.mem_filter.mp hx).2.1).symm.trans
    ((congrArg (fun d => d*(p*p)) h).trans (Nat.div_mul_cancel (Finset.mem_filter.mp hy).2.1))

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
