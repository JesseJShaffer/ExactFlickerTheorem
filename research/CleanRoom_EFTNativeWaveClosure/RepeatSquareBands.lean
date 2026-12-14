module

public import RotationFloor
public import SquarefreeLaneSupply

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def repShell (N : ℕ) := Finset.Ioc (N*N) (N*N+2*N)

def repLarge (T x : ℕ) : Prop := ∃ p ∈ x.primeFactors, T < p ∧ p*p ∣ x

instance repLargeTest (T x : ℕ) : Decidable (repLarge T x) := by
  unfold repLarge
  infer_instance

def repBand (N T : ℕ) : Finset ℕ :=
  (Finset.Ioc T (2*T)).biUnion fun p =>
    (repShell N).filter fun x => p.Prime ∧ p*p ∣ x

theorem rep_window_split {x T N : ℕ} (hx : x ∈ repShell N) (hs : repLarge T x) :
    repLarge (2*T) x ∨ x ∈ repBand N T := by
  obtain ⟨p,hp,ht,hd⟩ := hs
  rcases lt_or_ge (2*T) p with hg|hl
  · exact Or.inl ⟨p,hp,hg,hd⟩
  exact Or.inr (Finset.mem_biUnion.mpr ⟨p,Finset.mem_Ioc.mpr ⟨ht,hl⟩,
    Finset.mem_filter.mpr ⟨hx,Nat.prime_of_mem_primeFactors hp,hd⟩⟩)

theorem rep_clock_count (N p : ℕ) (hp : 0 < p) :
    (((repShell N).filter (fun x => p.Prime ∧ p*p ∣ x)).card : ℚ) ≤
      1+2*N/((p:ℚ)*p) := by
  refine le_trans ?_ (lane_middle_count 1 (N*N+1) N p hp)
  norm_cast
  refine Finset.card_le_card_of_injOn (fun x => x-(N*N+1)) ?_ ?_
  · intro x hx
    obtain ⟨hx,h,hd⟩ := Finset.mem_filter.mp hx
    have he := Finset.mem_Ioc.mp hx
    rw [Finset.mem_coe,laneMiddleHits,ite_eq_left (And.intro h h.not_dvd_one),
      Finset.mem_filter,Finset.mem_range,one_mul,Nat.sub_add_cancel he.1]
    exact ⟨by linarith [Nat.sub_add_cancel (show N*N+1 ≤ x from he.1)],hd⟩
  · intro x hx y hy h
    have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1).1
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hy).1).1
    change x-(N*N+1) = y-(N*N+1) at h
    rw [← Nat.sub_add_cancel (show N*N+1 ≤ x from h1),h,Nat.sub_add_cancel h2]

theorem rep_band_price {N T : ℕ} (ht : 0 < T) (hc : T^3 ≤ N) :
    ((repBand N T).card : ℚ)*T ≤ 3*N := by
  have h : ((repBand N T).card : ℚ) ≤
      ∑ _p ∈ Finset.Ioc T (2*T), (1+2*N/((T:ℚ)*T)) := by
    unfold repBand
    refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hu := (Finset.mem_Ioc.mp hp).1
    exact (rep_clock_count _ _ (ht.trans hu)).trans
      (add_le_add_right (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_self_le_mul_self (by positivity) (by exact_mod_cast hu.le))) _)
  have hi : 2*T-T=T := by rw [two_mul,Nat.add_sub_cancel]
  rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ioc,hi] at h
  refine (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg T)).trans ?_
  have hs : (T:ℚ)^2 ≤ N := by
    exact_mod_cast (Nat.pow_le_pow_right ht (by norm_num : 2 ≤ 3)).trans hc
  field_simp
  linarith only [hs]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
