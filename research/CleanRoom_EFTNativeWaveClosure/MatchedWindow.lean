module

public import MatchedBand

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem matched_divisor_price {N P v : ℕ} (hn : 200 ≤ N) (hp : P.Prime) (he : N < P)
    (hv : 0 < v) (hm : v ≤ N) (hh : P*v < (N+1)*(N+1)) :
    packedSum N v ≤ matchedOuter N (P*v) := by
  refine (matched_split (by norm_num : 0 < (2:ℕ)^16) hv hm (dvd_mul_left v P)).trans
    (add_le_add le_rfl ?_)
  split
  · rename_i hg
    have ha := dual_H_octaves (show 0<1 by norm_num) 16
    rw [mul_one,show slotH 1 = 1 by norm_num [slotH]] at ha
    rw [mul_comm]
    exact mul_le_mul (by norm_num at ha; norm_num; linarith) (matched_band_label hn hp he hv hh hg)
      (Nat.cast_nonneg _) (by norm_num)
  exact mul_nonneg (by norm_num) (matched_bands_pos _ _)

theorem matched_size {N a : ℕ} (hs : 2^(4*a+128) ≤ N) :
    200 ≤ N ∧ (2^a)^2 ≤ N ∧ 2^128*((↑((2:ℕ)^a)):ℚ)^4 ≤ N := by
  have hn : 200 ≤ N := (show 200 ≤ (2:ℕ)^8 by norm_num).trans
    ((Nat.pow_le_pow_right (by norm_num) (show 8 ≤ 4*a+128 by linarith)).trans hs)
  have hv : (2^a)^2 ≤ N := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by norm_num) (show a*2 ≤ 4*a+128 by linarith)).trans hs
  refine ⟨hn,hv,?_⟩
  exact_mod_cast (show 2^128*((2:ℕ)^a)^4 ≤ N by
    rw [← pow_mul,← pow_add,show 128+a*4=4*a+128 by ring]; exact hs)

theorem matched_prime_count {N a s : ℕ} (ha : 1350000 ≤ a) (hs : 2^(4*a+128) ≤ N)
    (hz : 0 < s) :
    1300000*((matchedPrimes N s).card:ℚ) ≤ (s:ℚ)*N := by
  let D := (2:ℕ)^a
  have hD : 0 < D := by unfold D; positivity
  have h0 := matched_size hs
  have hn : 0 < N := lt_of_lt_of_le (by norm_num) h0.1
  have h1 : D^2 ≤ s*N := h0.2.1.trans (Nat.le_mul_of_pos_left _ hz)
  have h2 : (1350000:ℚ) ≤ slotH (D^2) := by
    have hh := cube_center_octaves hn (a*2)
    push_cast at hh
    unfold D
    rw [← pow_mul]
    have ha' : (1350000:ℚ) ≤ a := by exact_mod_cast ha
    linarith only [hh,ha',mul_le_mul_of_nonneg_left (cube_octave_range hn).1
      (Nat.cast_nonneg (α:=ℚ) a)]
  have h3 : (matchedPrimes N s).card ≤ collarClearCount (s*N) (s*N) 1 (D^2) := by
    unfold collarClearCount
    rw [Nat.div_one,Nat.div_one]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hi,fun q hq hh => ?_⟩
    obtain ⟨hj,hq⟩ := Finset.mem_filter.mp hq
    have he := (hp.eq_one_or_self_of_dvd q hh).resolve_left hq.ne_one
    exact (((Finset.mem_Icc.mp hj).2.trans h1).trans_lt (Finset.mem_Ioc.mp hi).1).ne he
  have h4 := cube_window (s*N) (s*N) (D^2) (by norm_num : 0 < 1) (show 0 < D^2 by positivity)
  rw [Nat.cast_one,div_one,Nat.cast_mul,Nat.cast_pow,← pow_mul (D:ℚ)] at h4
  have ht := (Nat.cast_le (α:=ℚ)).mpr h3
  have he := div_le_div_of_nonneg_left (by positivity : 0 ≤ (s:ℚ)*N)
    (by norm_num : (0:ℚ)<1350000) h2
  have hb : (N:ℚ) ≤ (s:ℚ)*N := by exact_mod_cast Nat.le_mul_of_pos_left N hz
  have hc : 2^128*(D:ℚ)^4 ≤ N := h0.2.2
  linarith only [ht,h4,he,hb,hc,show 0 ≤ (D:ℚ)^4 by positivity]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
