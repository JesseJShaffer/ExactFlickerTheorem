module

public import VaughanFactorAxes
public import VaughanOwnerHead

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

def vaughanLow (z T : ℕ) : ℚ :=
  shadowDivisorWeight z.primeFactors (fun d => if d ≤ T then 1 else 0)

def vaughanHigh (z T : ℕ) : ℚ :=
  shadowDivisorWeight z.primeFactors (fun d => if T < d then 1 else 0)

/-- Toggle the actual first owner. The unit is the sole positive-integer
exception, even when a later source has exponent greater than one. -/
theorem vaughan_all_rank_transfer {z : ℕ} (hz : 0 < z) (T : ℕ) :
    vaughanHigh z T + vaughanLow z T = if z = 1 then 1 else 0 := by
  by_cases h : z = 1
  · subst z
    by_cases ht : T < 1 <;> simp [vaughanLow, vaughanHigh, shadowDivisorWeight, ht,
      show (1 ≤ T) ↔ ¬ T < 1 from not_lt.symm]
  have hp : z.minFac ∈ z.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime h, Nat.minFac_dvd z, hz.ne'⟩
  rw [ite_eq_right h]
  have hh : vaughanHigh z T + vaughanLow z T =
      shadowDivisorWeight z.primeFactors (fun _ => 1) := by
    unfold vaughanHigh vaughanLow shadowDivisorWeight
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hs : (∏ p ∈ S, p) ≤ T
    · simp [hs, not_lt.mpr hs]
    · simp [hs, lt_of_not_ge hs]
  rw [hh, shadow_divisor_weight_pivot hp]
  simp [shadowDivisorWeight]

/-- On an addressed product with Kc below the square, replace every
unplaced upper mark by the opposite sign on the supported prefix. -/
theorem vaughan_supported_fiber {N M z A T : ℕ}
    (hx : N*N < M*z) (hM : M ≤ N*N) (hT : A ≤ T) :
    vaughanHigh z (max A T) = -vaughanLow z T := by
  have hz : 1 < z := by
    by_contra! h
    have hle := Nat.mul_le_mul_left M h
    rw [mul_one] at hle
    exact hx.not_ge (hle.trans hM)
  rw [max_eq_right hT]
  exact eq_neg_of_add_eq_zero_left (by
    rw [vaughan_all_rank_transfer (by linarith), ite_eq_right hz.ne'])

/-- Above the square root of the cutoff the whole signed tail is the
number of small source labels less one. Multiplicities stay in z. -/
theorem vaughan_above_square_exact {z A : ℕ} (hz : 1 < z) (hA : 1 ≤ A)
    (hcut : A < z.minFac * z.minFac) :
    vaughanHigh z A = ((z.primeFactors.filter (· ≤ A)).card : ℚ) - 1 := by
  let S := z.primeFactors
  let J := S.filter (· ≤ A)
  let M := S.powerset.filter (fun t => (∏ p ∈ t, p) ≤ A)
  have hpos (p : ℕ) (hp : p ∈ S) : 1 ≤ p := (Nat.mem_primeFactors.mp hp).1.one_lt.le
  have hmin (p : ℕ) (hp : p ∈ S) : z.minFac ≤ p :=
    Nat.minFac_le_of_dvd (Nat.mem_primeFactors.mp hp).1.two_le (Nat.mem_primeFactors.mp hp).2.1
  have hset : M = insert ∅ (J.image (fun p => ({p} : Finset ℕ))) := by
    ext t
    constructor
    · intro ht
      obtain ⟨hts, hclip⟩ := Finset.mem_filter.mp ht
      have hsub := Finset.mem_powerset.mp hts
      have hc := vaughan_crossing_rank_one hsub hpos
        (fun r hr s hs _ => hcut.trans_le (Nat.mul_le_mul (hmin r hr) (hmin s hs))) hclip
      by_cases ht0 : t = ∅
      · exact Finset.mem_insert.mpr (Or.inl ht0)
      obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp
        (le_antisymm hc (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ht0)))
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
        ⟨p, Finset.mem_filter.mpr ⟨hsub (Finset.mem_singleton_self p), by simpa using hclip⟩, rfl⟩))
    · intro ht
      rcases Finset.mem_insert.mp ht with rfl | hm
      · simp [M, hA]
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
      simp [M, h1, h2]
  have hlow : vaughanLow z A = 1 - (J.card : ℚ) := by
    have heq : vaughanLow z A = ∑ t ∈ M, (-1 : ℚ) ^ t.card := by
      unfold vaughanLow shadowDivisorWeight M S
      simp only [Finset.sum_filter, mul_ite, mul_one, mul_zero]
    have hne : (∅ : Finset ℕ) ∉ J.image (fun p => ({p} : Finset ℕ)) := by simp
    have hinj : Function.Injective (fun p : ℕ => ({p} : Finset ℕ)) := by
      intro a b h
      simpa using h
    rw [heq, hset, Finset.sum_insert hne, Finset.sum_image hinj.injOn]
    simp [sub_eq_add_neg]
  have hall := vaughan_all_rank_transfer (show 0 < z by linarith) A
  rw [ite_eq_right hz.ne', hlow] at hall
  change vaughanHigh z A = (J.card : ℚ) - 1
  linarith

/-- A larger signed first-owner panel keeps the two marked labels on
the B axis and the entire lower predecessor mask on the q,c axis. -/
theorem vaughan_singleton_panel {B q c p s D : ℚ}
    (hB : B ≤ 934/1000) (hq : q ≤ 15/100) (hc : c ≤ 7/100)
    (hp : p ≤ 1/40) (hs : s ≤ 1/25) (hD : D ≤ 3/40) :
    B+p+s ≤ 999/1000 ∧ q+c+D ≤ 295/1000 := by
  constructor <;> linarith

/-- On the complementary branch, failure of the Bc trial at A and of
the three original placements gives a lower bound on the prime mark. -/
theorem vaughan_missing_prime_mark {B q c : ℚ}
    (hB : B ≤ 199/200) (hq : q ≤ 1/5)
    (hK : 501/500 ≤ B+q) (hc : 1/20 ≤ c)
    (hfail : ∀ d ∈ ({0, 1/25, c} : Finset ℚ),
      B+d ≤ 999/1000 → 997/1000 + (B+d)/4 < B+q+1/25+c)
    (hBc : 999/1000 < B+c) :
    5869/5000 < B+q+c ∧ 999/1000-B < c := by
  refine ⟨?_, by linarith⟩
  by_contra! hbad
  rcases vaughan_triangular_axis hB hK hq le_rfl hc (by linarith) with h | h | h
  · exact (hfail 0 (by simp) (by linarith)).not_ge (by linarith)
  · exact (hfail (1/25) (by simp) h.1).not_ge h.2
  · exact (hfail c (by simp) h.1).not_ge h.2

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
