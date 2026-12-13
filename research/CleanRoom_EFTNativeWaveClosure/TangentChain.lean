module

public import TangentPlacement

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem tangent_block_count {N T j : ℕ} (hn : T^4 ≤ N) (hD : 64*2^j ≤ N)
    {p u a b c d : ℕ} (hx : tangentPair N p u) (hf : tangentFace T p u a b c d)
    (ha : (2^j)^16 ≤ a) (hc : (2^j)^16 ≤ c)
    {S : Finset (ℕ × ℕ)} (hy : tangentCluster N S)
    (hs : ∀ z∈S,u≤z.2 ∧ z.2<u+a*c) :
    j^2*S.card ≤ 728*(a*c) := by
  have hp (z : ℕ × ℕ) (hz : z∈S) : z.1.Prime ∧ 2^j<z.1 ∧ z.2.Prime ∧ 2^j<z.2 := by
    obtain ⟨hp,hu,hl,hr,hb,_⟩ := hy z hz
    exact ⟨hp,by linarith,hu,by linarith⟩
  have hh := tangent_mask_map (Nat.one_le_pow j 2 (by norm_num)) hp
    (fun z hz => tangent_placed hx hf hn (hy z hz) (hs z hz).1 (hs z hz).2)
  have hv := (mul_le_mul_of_nonneg_left hh (sq_nonneg (j:ℚ))).trans
    (tangent_scaled_plane hf.2.2.2.2.2.2.2.1 _ _ ha hc)
  rw [mul_assoc (728:ℚ)] at hv
  exact_mod_cast hv

def tangentRegular (T j : ℕ) (z : ℕ × ℕ) : Prop :=
  ∃ a b c d,tangentFace T z.1 z.2 a b c d ∧ (2^j)^16≤a ∧ (2^j)^16≤c

theorem tangent_chain_bound {N T j : ℕ} (hn : T^4 ≤ N) (hD : 64*2^j ≤ N)
    {S : Finset (ℕ × ℕ)} (hy : tangentCluster N S)
    (hs : ∀ z∈S,tangentRegular T j z) {L : ℕ}
    (hl : L ≤ 128*N+T*T) (hr : ∀ z∈S,L≤z.2) :
    j^2*S.card+728*L ≤ 728*(128*N+T*T) := by
  induction S using Finset.strongInductionOn generalizing L with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simpa [h] using Nat.mul_le_mul_left 728 hl
    obtain ⟨x,hx,hm⟩ := Finset.exists_min_image S Prod.snd h
    obtain ⟨a,b,c,d,hf,ha,hc⟩ := hs x hx
    let U := x.2+a*c
    let V := S.filter fun z => z.2 < U
    have hu : U ≤ 128*N+T*T :=
      Nat.add_le_add (hy x hx).2.2.2.2.2.1 (Nat.mul_le_mul hf.2.2.2.2.1 hf.2.2.2.2.2.1)
    have hv : V ⊆ S := Finset.filter_subset _ _
    have hxv : x ∈ V := Finset.mem_filter.mpr ⟨hx,Nat.lt_add_of_pos_right
      (Nat.mul_pos hf.1 hf.2.1)⟩
    have hb := tangent_block_count hn hD (hy x hx) hf ha hc
      (S:=V) (fun z hz => hy z (hv hz)) (fun z hz => ⟨hm z (hv hz),(Finset.mem_filter.mp hz).2⟩)
    have hw : S \ V ⊂ S :=
      ⟨Finset.sdiff_subset,fun h' => (Finset.mem_sdiff.mp (h' hx)).2 hxv⟩
    have he := ih (S \ V) hw (fun z hz => hy z (hw.1 hz))
      (fun z hz => hs z (hw.1 hz)) hu (fun z hz => le_of_not_gt fun hl' =>
        (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨hw.1 hz,hl'⟩))
    dsimp only [U] at he
    rw [← Finset.card_sdiff_add_card_eq_card hv,mul_add]
    linarith only [hb,he,hr x hx]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
