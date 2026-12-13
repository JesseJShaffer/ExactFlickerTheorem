module

public import PackedOuterPrime

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def packedExterior (N x : ℕ) := ∃ p ∈ x.primeFactors,N < p

instance packedExteriorTest (N x : ℕ) : Decidable (packedExterior N x) := by
  unfold packedExterior
  infer_instance

def packedMulti (N x : ℕ) := packedExterior N x ∧ 2 ≤ (sharpFrontierSources N x).card

instance packedMultiTest (N x : ℕ) : Decidable (packedMulti N x) := by
  unfold packedMulti
  infer_instance

def packedOuterCharge (N x : ℕ) : ℚ :=
  if packedMulti N x then |taperedDebit N N.factorial x| else 0

theorem packed_outer_pos (N x : ℕ) : 0 ≤ packedOuterCharge N x := by
  unfold packedOuterCharge
  split <;> positivity

theorem packed_outer_source {N x p u : ℕ} (hpr : p.Prime) (hp : N < p) (he : p*u=x) (hu : 0 < u) :
    sharpFrontierSources N x ⊆ u.primeFactors := by
  intro q hq
  obtain ⟨hi,hq,hd,_⟩ := Finset.mem_filter.mp hq
  have hh : q < p := (Finset.mem_Icc.mp hi).2.trans_lt hp
  rw [← he] at hd
  refine Nat.mem_primeFactors.mpr ⟨hq,?_,hu.ne'⟩
  exact (hq.dvd_mul.mp hd).resolve_left (fun h => hh.ne
    ((hpr.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one))

theorem packed_outer_bound {N M x : ℕ} (hM : 0 < M) (hn : 2 ≤ N)
    (hl : N*N < x) (hh : x < (N+1)*(N+1)) :
    packedOuterCharge N x ≤ (N.factorial:ℚ)*
      (packedSum (N/M) x + (if packedNear N M x then (M:ℚ)*N else 0)) := by
  unfold packedOuterCharge
  split
  · rename_i h
    obtain ⟨⟨p,hp,hg⟩,hc⟩ := h
    obtain ⟨hpr,⟨u,he⟩,_⟩ := Nat.mem_primeFactors.mp hp
    have hu : 0 < u := Nat.pos_of_mul_pos_left (show 0 < p*u by rw [← he]; exact Nat.zero_lt_of_lt hl)
    have hn' : u ≤ N := by
      by_contra! h
      exact hh.not_ge ((Nat.mul_le_mul hg h).trans_eq he.symm)
    have hs := packed_outer_source hpr hg he.symm hu
    refine (packed_physical hu hn' hl hs hc).trans (mul_le_mul_of_nonneg_left
      ((packed_split hM hu hn' (show u ∣ x by rw [he]; exact dvd_mul_left _ _)).trans
        (add_le_add_right ?_ _)) (Nat.cast_nonneg _))
    split
    · rename_i hk
      have h1 : N < u*M := (Nat.div_lt_iff_lt_mul hM).mp hk
      have h2 : x ≤ 2*N*N := by nlinarith
      have h3 : p*N < (2*M*N)*N := calc
        p*N < p*(u*M) := Nat.mul_lt_mul_of_pos_left h1 (Nat.zero_lt_of_lt hg)
        _ = x*M := by rw [he,mul_assoc]
        _ ≤ 2*N*N*M := Nat.mul_le_mul_right _ h2
        _ = (2*M*N)*N := by ring
      have hp' := lt_of_mul_lt_mul_right' h3
      have hx : packedNear N M x := ⟨p,Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨hg,hp'.le.trans (Nat.le_add_left _ _)⟩,hpr⟩,
          by rw [he]; exact dvd_mul_right _ _⟩
      rw [ite_eq_left hx]
    split <;> positivity
  have h := packed_sum_pos (N/M) x
  split <;> positivity


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
