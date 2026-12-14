module

public import InteriorPivotBoundary
public import EulerHeadRecursion
public import ReciprocalDepthMoment

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

def shortLayer (N j : ℕ) (S : Finset ℕ) : ℚ := (interiorMiddle N j S).card

theorem short_layer_total (N j : ℕ) (S : Finset ℕ) :
    shortLayer N j S =
    ∑ t ∈ S.powersetCard j, if (∏ p ∈ t, p) ≤ N then (1:ℚ) else 0 := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem short_layer_signs (N : ℕ) (S : Finset ℕ) :
    fullShadowLow S N = ∑ j ∈ Finset.range (S.card+1), (-1:ℚ)^j * shortLayer N j S := by
  rw [fullShadowLow,shadowDivisorWeight,Finset.sum_powerset]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [short_layer_total,Finset.mul_sum]
  exact Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_powersetCard.mp ht).2]

theorem short_layer_cap (N j : ℕ) (S : Finset ℕ) :
    shortLayer N j S ≤ (S.card.choose j : ℚ) := by
  unfold shortLayer interiorMiddle
  exact_mod_cast ((Finset.card_filter_le _ _).trans_eq (Finset.card_powersetCard _ _))

theorem short_layer_mirror {N i j : ℕ} {S : Finset ℕ} (hc : S.card = i+j)
    (hl : N*N < ∏ p ∈ S, p) (hu : (∏ p ∈ S, p) < (N+1)*(N+1)) :
    shortLayer N i S + shortLayer N j S = (S.card.choose i : ℚ) := by
  let f := fun t : Finset ℕ => if (∏ p ∈ t, p) ≤ N then (1:ℚ) else 0
  have hs : (∑ t ∈ S.powersetCard i, f (S \ t)) = shortLayer N j S := by
    rw [short_layer_total]
    refine Finset.sum_bij (fun t _ => S \ t) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro t ht
      obtain ⟨ha,hb⟩ := Finset.mem_powersetCard.mp ht
      exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset,by
        rw [Finset.card_sdiff_of_subset ha,hc,hb,Nat.add_sub_cancel_left]⟩
    · intro t ht u hu he
      simpa only [Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp ht).1,
        Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hu).1] using
          congrArg (fun t => S \ t) he
    · intro t ht
      obtain ⟨ha,hb⟩ := Finset.mem_powersetCard.mp ht
      refine ⟨S \ t, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset,?_⟩,
        Finset.sdiff_sdiff_eq_self ha⟩
      rw [Finset.card_sdiff_of_subset ha,hc,hb,Nat.add_sub_cancel]
  have ht : (∑ _t ∈ S.powersetCard i, (1:ℚ)) = (S.card.choose i : ℚ) := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_powersetCard]
  rw [← hs,short_layer_total,← Finset.sum_add_distrib,← ht]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hm : (∏ p ∈ S \ t, p)*(∏ p ∈ t, p) = ∏ p ∈ S, p :=
    Finset.prod_sdiff (Finset.mem_powersetCard.mp ht).1
  unfold f
  split_ifs with h e e
  · exact (hl.not_ge (hm.symm.le.trans (Nat.mul_le_mul e h))).elim
  · ring
  · ring
  · exact (hu.not_ge ((Nat.mul_le_mul (Nat.lt_of_not_ge e) (Nat.lt_of_not_ge h)).trans_eq hm)).elim

theorem interior_layer_pivots {S : Finset ℕ} {i : ℕ} (N : ℕ) (hpos : ∀ p ∈ S, 0 < p) :
    ((i:ℚ)+1)*shortLayer N (i+1) S ≤ ((S.card:ℚ)-i)*shortLayer N i S := by
  let f := fun k (t : Finset ℕ) => if t.card = k then
    (if (∏ r ∈ t, r) ≤ N then (1:ℚ) else 0) else 0
  have ht (k : ℕ) : ∑ t ∈ S.powerset, f k t = shortLayer N k S := by
    unfold f
    rw [← Finset.sum_filter,← Finset.powersetCard_eq_filter,short_layer_total]
  have hs (k : ℕ) : ∑ p ∈ S, ∑ t ∈ (S.erase p).powerset, f k t =
      ((S.card:ℚ)-k)*shortLayer N k S := by
    rw [interior_omit_count,← ht,Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hh : t.card = k
    · rw [hh]
    · simp [f,hh]
  have hb : (S.card:ℚ)*shortLayer N (i+1) S ≤
      ((S.card:ℚ)-(↑(i+1:ℕ):ℚ))*shortLayer N (i+1) S + ((S.card:ℚ)-i)*shortLayer N i S := by
    rw [← hs,← hs,← ht,← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    conv_lhs => rw [← Finset.insert_erase hp,Finset.sum_powerset_insert (Finset.notMem_erase _ _)]
    apply add_le_add le_rfl
    refine Finset.sum_le_sum fun t ht => ?_
    have hn : p ∉ t := fun h => Finset.notMem_erase p S (Finset.mem_powerset.mp ht h)
    have hm := Nat.le_mul_of_pos_left (∏ r ∈ t, r) (hpos p hp)
    simp only [f, Finset.card_insert_of_notMem hn, Nat.add_right_cancel_iff,Finset.prod_insert hn]
    split_ifs <;> norm_num1
    exact (show ¬(∏ r ∈ t, r) ≤ N from by assumption) (hm.trans (by assumption))
  push_cast at hb
  linarith only [hb]

/-- On nine distinct labels, complementary layers leave a one-sided
five-ninths charge on the short four-label faces. -/
theorem interior_nine_saving {N : ℕ} {S : Finset ℕ} (hc : S.card = 9)
    (hn : 1 ≤ N) (hp : ∀ p ∈ S, 0 < p) (ht : ∀ p ∈ S, p ≤ N)
    (hl : N*N < ∏ p ∈ S, p) (hu : (∏ p ∈ S, p) < (N+1)*(N+1)) :
    9 * fullShadowLow S N ≤ 5 * shortLayer N 4 S := by
  have h0 : shortLayer N 0 S = 1 := by
    rw [short_layer_total,Finset.powersetCard_zero,Finset.sum_singleton, Finset.prod_empty,ite_eq_left hn]
  have h1 : shortLayer N 1 S = 9 := by
    rw [short_layer_total,Finset.powersetCard_one,Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk,Finset.prod_singleton]
    rw [Finset.sum_congr rfl (fun p h => ite_eq_left (ht p h)),
      Finset.sum_const,nsmul_eq_mul,hc]
    norm_num
  have h2 := short_layer_cap N 2 S
  have h4 := short_layer_cap N 4 S
  have h34 := interior_layer_pivots (i := 3) N hp
  have h09 := short_layer_mirror (i := 0) (j := 9) hc hl hu
  have h18 := short_layer_mirror (i := 1) (j := 8) hc hl hu
  have h27 := short_layer_mirror (i := 2) (j := 7) hc hl hu
  have h36 := short_layer_mirror (i := 3) (j := 6) hc hl hu
  have h45 := short_layer_mirror (i := 4) (j := 5) hc hl hu
  norm_num [hc,Nat.choose] at h2 h4 h34 h09 h18 h27 h36 h45
  rw [short_layer_signs,hc]
  norm_num [Finset.sum_range_succ]
  linarith only [h0,h1,h2,h4,h34,h09,h18,h27,h36,h45]

/-- A short label has j+1 opposite sources. Each contributes its
clipped remainder on the same factorization. -/
theorem interior_opposite_tilt {N j : ℕ} {S : Finset ℕ}
    (f : ℕ → ℚ) (b : ℚ) (hc : S.card = 2*j+1) :
    ∑ t ∈ interiorMiddle N j S, (((j:ℚ)+1)*b - ∑ p ∈ S \ t, f p) ≤
      ∑ t ∈ interiorMiddle N j S, ∑ p ∈ S \ t, max 0 (b - f p) := by
  refine Finset.sum_le_sum fun t ht => ?_
  obtain ⟨hs,hj⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1
  have he : (S \ t).card = j+1 := by
    rw [Finset.card_sdiff_of_subset hs,hc,hj]
    exact Nat.sub_eq_of_eq_add (by ring)
  have hh : (∑ _p ∈ S \ t, b) = ((j:ℚ)+1)*b := by
    rw [Finset.sum_const,nsmul_eq_mul,he]
    push_cast
    rfl
  rw [← hh,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun _ _ => le_max_right _ _

open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
  (b_pulse_z)

/-- A cleared short product carries the entire inverse bank onto its quotient.
The Euler face must depend on the sign of the retained coefficient. -/
theorem interior_signed_transfer {x d u : ℕ} {ps : List ℕ} (hx : x = d*u) (hu : 1 ≤ u)
    (hp : ∀ p ∈ ps, p.Prime) (hd : ∀ p ∈ ps, ¬ p ∣ d) (s a : ℚ) :
    let f := fun p => (b_pulse_z u p : ℚ)
    a * eulerFold f ps s (if 0 ≤ a then false else true) ≤
      a * (if ∀ p ∈ ps, ¬p ∣ x then (1:ℚ) else 0) ∧
    a * (if ∀ p ∈ ps, ¬p ∣ x then (1:ℚ) else 0) ≤
      a * eulerFold f ps s (if 0 ≤ a then true else false) := by
  intro f
  have ht : (∀ p ∈ ps, ¬ p ∣ x) ↔ (∀ p ∈ ps, ¬ p ∣ u) := by
    rw [hx]
    exact ⟨fun h p hm he => h p hm (dvd_mul_of_dvd_right he _),
      fun h p hm he => ((hp p hm).dvd_mul.mp he).elim (hd p hm) (h p hm)⟩
  have hb := euler_physical_flicker hu (fun p h => (hp p h).two_le) s
  simp only [ht]
  by_cases ha : 0 ≤ a
  · simp only [ha,ite_true]
    exact ⟨mul_le_mul_of_nonneg_left hb.1 ha,mul_le_mul_of_nonneg_left hb.2 ha⟩
  · simp only [ha,ite_false]
    have ha' := (lt_of_not_ge ha).le
    exact ⟨mul_le_mul_of_nonpos_left hb.2 ha',mul_le_mul_of_nonpos_left hb.1 ha'⟩

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
