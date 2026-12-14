module

public import TangentFloor

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def spreadCut (N G : ℕ) := N/(8*G^3)

def spreadRoot (N p : ℕ) :=
  Nat.findGreatest (fun g => 8*g^3*p ≤ N) N

theorem spread_bounds {p N G : ℕ} (hp : 0<p) (hg : 0<G) (hc : p≤spreadCut N G) :
    G≤spreadRoot N p ∧ 8*(spreadRoot N p)^3*p≤N := by
  have hs := (Nat.le_div_iff_mul_le (by positivity : 0<8*G^3)).mp hc
  rw [mul_comm] at hs
  have hv := (Nat.le_self_pow (by norm_num : 3≠0) G).trans
    ((Nat.le_mul_of_pos_left _ (show 0<8 by norm_num)).trans
      ((Nat.le_mul_of_pos_right _ hp).trans hs))
  exact ⟨Nat.le_findGreatest hv hs,Nat.findGreatest_spec (P:=fun g => 8*g^3*p≤N) hv hs⟩

theorem spread_octave {N H : ℕ} (hn : 0<N) :
    (∑ p ∈ rungPrimes H \ rungPrimes (H/2),slotCenter N p/p) ≤ 3 := by
  by_cases hz : H=0
  · simp [hz]
  let t := H/2+1
  have ht : 0<t := Nat.succ_pos _
  have hu : H≤2*t := by unfold t; linarith [Nat.mod_add_div H 2,Nat.mod_lt H (by norm_num : 0<2)]
  let B := t*(2*t).choose t
  have hb : 0<B := Nat.mul_pos ht (Nat.choose_pos (by linarith))
  have hk (p : ℕ) (hp : p ∈ rungPrimes H \ rungPrimes (H/2)) : p.Prime ∧ t≤p ∧ p≤2*t := by
    obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hr,hp'⟩ := Finset.mem_filter.mp h
    exact ⟨hp',lt_of_not_ge fun ht' => h' (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp'.pos,ht'⟩,hp'⟩), (Finset.mem_Icc.mp hr).2.trans hu⟩
  have hd : rungPrimes H \ rungPrimes (H/2) ⊆ B.primeFactors := by
    intro p hp
    obtain ⟨he,h1,h2⟩ := hk p hp
    refine Nat.mem_primeFactors.mpr ⟨he,?_,hb.ne'⟩
    rcases h1.eq_or_lt with hy|hy
    · rw [← hy]; exact dvd_mul_right _ _
    have hf := Nat.choose_mul_factorial_mul_factorial (by linarith : t≤2*t)
    rw [show 2*t-t=t by rw [two_mul,Nat.add_sub_cancel]] at hf
    have ha := he.dvd_factorial.mpr h2
    rw [← hf] at ha
    have h0 : ¬p∣t.factorial := fun hh => hy.not_ge (he.dvd_factorial.mp hh)
    exact dvd_mul_of_dvd_right ((he.dvd_mul.mp ((he.dvd_mul.mp ha).resolve_right h0)).resolve_right h0) _
  have hw : B≤2^(3*t) := by
    rw [show 3*t=t+2*t by ring,pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.choose_le_two_pow _ _)
  have hv := (slot_center_row hn hb hd).trans ((slot_center_mono N hw).trans (slot_center_octave hn _))
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ)<t)
  rw [Finset.mul_sum]
  refine le_trans (b:=∑ p ∈ rungPrimes H \ rungPrimes (H/2),slotCenter N p) ?_ (hv.trans_eq (by push_cast;ring))
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨he,h1,_⟩ := hk p hp
  rw [← mul_div_assoc,div_le_iff₀ (by exact_mod_cast he.pos : 0<(p:ℚ)),mul_comm _ (p:ℚ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (slot_center_nonneg _ he.pos)


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
