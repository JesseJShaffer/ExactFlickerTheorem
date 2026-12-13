module

public import MatchedDivisors

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def matchedPrimes (N s : ℕ) := (Finset.Ioc (s*N) (s*N+s*N)).filter Nat.Prime
def matchedHit (N s x : ℕ) := ∃ p ∈ matchedPrimes N s, p ∣ x

instance matchedHitTest (N s x : ℕ) : Decidable (matchedHit N s x) := by
  unfold matchedHit
  infer_instance

def matchedBands (N x : ℕ) : ℚ :=
  ∑ j ∈ Finset.range 17,if matchedHit N (2^j) x then
    101*(N:ℚ)/(100*(2:ℚ)^j) else 0

def matchedOuter (N x : ℕ) : ℚ :=
  packedSum (N/(2^16)) x + 17*matchedBands N x

theorem matched_bands_pos (N x : ℕ) : 0 ≤ matchedBands N x :=
  Finset.sum_nonneg fun _ _ => by split <;> positivity

theorem matched_outer_pos (N x : ℕ) : 0 ≤ matchedOuter N x :=
  add_nonneg (packed_sum_pos _ _) (mul_nonneg (by norm_num) (matched_bands_pos _ _))

theorem matched_octave_exists {N P : ℕ} (he : N < P) {k : ℕ} (hp : P ≤ 2^k*N) :
    ∃ j ∈ Finset.range k, 2^j*N < P ∧ P ≤ 2^j*N+2^j*N := by
  induction k with
  | zero => simp only [pow_zero,one_mul] at hp; exact (he.not_ge hp).elim
  | succ k ih =>
    rcases le_or_gt P (2^k*N) with h|h
    · obtain ⟨j,hj,hb⟩ := ih h
      exact ⟨j,Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans (Nat.lt_succ_self _)),hb⟩
    refine ⟨k,Finset.mem_range.mpr (Nat.lt_succ_self _),h,?_⟩
    rw [pow_succ',mul_assoc] at hp
    linarith

theorem matched_band_label {N P v : ℕ} (hn : 200 ≤ N)
    (hp : P.Prime) (he : N < P) (_hv : 0 < v) (hh : P*v < (N+1)*(N+1))
    (hg : N/(2^16) < v) :
    (v:ℚ) ≤ matchedBands N (P*v) := by
  have hn' : 0<N := by linarith
  have h1 := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < (2:ℕ)^16)).mp hg
  have h2 : 100*(P*v) ≤ 101*(N*N) := by nlinarith
  have h3 : P*N < (2^17*N)*N := calc
    P*N < P*(v*2^16) := Nat.mul_lt_mul_of_pos_left h1 hp.pos
    _ = P*v*2^16 := by ring
    _ ≤ 2*N*N*2^16 := Nat.mul_le_mul_right _ (by nlinarith)
    _ = (2^17*N)*N := by ring
  obtain ⟨j,hj,hlo,hhi⟩ := matched_octave_exists he (lt_of_mul_lt_mul_right' h3).le
  have ht : matchedHit N (2^j) (P*v) := ⟨P,Finset.mem_filter.mpr
    ⟨Finset.mem_Ioc.mpr ⟨hlo,hhi⟩,hp⟩,dvd_mul_right _ _⟩
  have hw : v*(100*2^j) ≤ 101*N := by
    apply le_of_mul_le_mul_right _ hn'
    linarith only [h2,Nat.mul_le_mul_right v hlo.le]
  unfold matchedBands
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by split <;> positivity) hj)
  rw [ite_eq_left ht]
  exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hw)

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
