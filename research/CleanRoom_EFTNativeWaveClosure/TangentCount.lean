module

public import TangentChain

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem tangent_scale {N j : ℕ} (hj : 1≤j) (hn : 2^(j*192)≤N) :
    let D := 2^j
    let G := D^16
    let T := G^3
    T^4≤N ∧ 16384≤T ∧ 2*G≤T ∧ 64*D≤N ∧ j^2*(G*G)≤T := by
  let D := (2:ℕ)^j
  have hd : 2 ≤ D := by
    simpa [D] using Nat.pow_le_pow_right (show 0<(2:ℕ) by norm_num) hj
  have he : 65536 ≤ D^16 := by
    exact le_trans (by norm_num : 65536≤2^16) (Nat.pow_le_pow_left hd 16)
  have hf : D^16 ≤ (D^16)^3 := Nat.le_self_pow (by norm_num) _
  have ht : (D^16)^3 ≤ ((D^16)^3)^4 := Nat.le_self_pow (by norm_num) _
  have hv : ((D^16)^3)^4 ≤ N := by
    unfold D
    rw [← pow_mul,← pow_mul,← pow_mul]
    exact hn
  have hG : 2 * D^16 ≤ (D^16)^3 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ ((show 2≤D^16 by linarith).trans
      (Nat.le_self_pow (by norm_num) _))
  have hN : 64*D ≤ N := by
    have hw : 64≤D^15 := le_trans (by norm_num : 64≤2^15) (Nat.pow_le_pow_left hd _)
    exact (Nat.mul_le_mul_right D hw).trans (by
      rw [← pow_succ]
      exact hf.trans (ht.trans hv))
  have hu : j^2 ≤ D^16 := (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=j)).le 2).trans
    (Nat.pow_le_pow_right (show 0<D by linarith) (by norm_num))
  exact ⟨hv,by change 16384≤(D^16)^3; linarith,hG,hN,
    (Nat.mul_le_mul_right (D^16*D^16) hu).trans (by change _ ≤ (D^16)^3; exact le_of_eq (by ring))⟩

theorem tangent_pair_count {N j : ℕ} (hj : 1≤j) (hn : 2^(j*192)≤N)
    {S : Finset (ℕ × ℕ)} (hx : tangentCluster N S) :
    j^2*S.card ≤ 100000*N := by
  let G := ((2:ℕ)^j)^16
  let T := G^3
  obtain ⟨ht,hl,hg,hD,hE⟩ := tangent_scale hj hn
  have ht' : 0<T := lt_of_lt_of_le (by norm_num : 0<16384) hl
  have hab : G≤T := (Nat.le_mul_of_pos_left G (by norm_num : 0<2)).trans hg
  let E := tangentExceptions T G S
  have hb : j^2*E.card ≤ 2100*N := by
    have he : T*E.card ≤ G*G*(2100*N) := tangent_exceptions_bound ht ht' hab hx
    apply le_of_mul_le_mul_left _ ht'
    change j^2*(G*G)≤T at hE
    linarith only [Nat.mul_le_mul_left (j^2) he,Nat.mul_le_mul_right (2100*N) hE]
  have hc := tangent_chain_bound ht hD (S:=S \ E) (fun z hz => hx z (Finset.mem_sdiff.mp hz).1)
    (fun _ hz => tangent_regular_face hl hg hx hz) (Nat.zero_le _) (fun _ _ => Nat.zero_le _)
  have hw : T*T≤N := by
    exact (Nat.le_mul_self _).trans ((show T*T*(T*T)=T^4 by ring).le.trans ht)
  change j^2*(S \ E).card+728*0 ≤ 728*(128*N+T*T) at hc
  refine (Nat.mul_le_mul_left (j^2)
    (Finset.card_le_card_sdiff_add_card (s:=S) (t:=E))).trans ?_
  linarith only [hb,hc,hw]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
