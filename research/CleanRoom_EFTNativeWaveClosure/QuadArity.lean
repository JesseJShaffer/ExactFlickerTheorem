module

public import QuadRelay

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem quad_arity_cut {d x : ℕ} (hd : 0<d) (he : d<x) (hv : d ∣ x) :
    d.primeFactorsList.length < x.primeFactorsList.length := by
  obtain ⟨m,hm⟩ := hv
  have hx := hd.trans he
  have hp : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ hx : 0<d*m)
  have hu : m.primeFactorsList ≠ [] := by
    intro ht
    have hl := Nat.prod_primeFactorsList hp.ne'
    rw [ht,List.prod_nil] at hl
    rw [hm,← hl,mul_one] at he
    exact (lt_irrefl _ he)
  rw [hm,(Nat.perm_primeFactorsList_mul hd.ne' hp.ne').length_eq,List.length_append]
  exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr hu)

theorem quad_triple_stop {N x a b c : ℕ} (hn : 0<N) (hl : N*N < x)
    (hk : x.primeFactorsList.length ≤ 3) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (he : a*b*c ≤ N) : ¬a*b*c ∣ x := by
  intro hd
  have h := quad_arity_cut (Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hc.pos)
    ((he.trans (Nat.le_mul_of_pos_right N hn)).trans_lt hl) hd
  rw [(Nat.perm_primeFactorsList_mul (Nat.mul_pos ha.pos hb.pos).ne' hc.ne_zero).length_eq,
    List.length_append,(Nat.perm_primeFactorsList_mul ha.ne_zero hb.ne_zero).length_eq,
    List.length_append,Nat.primeFactorsList_prime ha,Nat.primeFactorsList_prime hb,
    Nat.primeFactorsList_prime hc,List.length_singleton] at h
  norm_num at h
  linarith only [h,hk]

theorem quad_visible_unique {N x p : ℕ} (hl : N*N < x)
    (hk : x.primeFactorsList.length ≤ 3) (hp : p.Prime) (hd : p ∣ x) :
    (quadVisible (quadGate N p) (x/p)).card ≤ 1 := by
  let h := quadGate N p
  have hx := Nat.zero_lt_of_lt hl
  have hm : p*h ≤ N := (Nat.le_mul_of_pos_left _ (show 0<64 by norm_num)).trans (quad_gate_size N p)
  have hb : h ≤ N := (Nat.le_mul_of_pos_left h hp.pos).trans hm
  have he := Nat.mul_div_cancel' hd
  have hy : h*h < x/p := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le p)
    rw [he,← mul_assoc]
    exact (Nat.mul_le_mul hm hb).trans_lt hl
  have ht := Nat.div_pos (Nat.le_of_dvd hx hd) hp.pos
  have hz := (Nat.perm_primeFactorsList_mul hp.ne_zero ht.ne').length_eq
  rw [he,List.length_append,Nat.primeFactorsList_prime hp,List.length_singleton] at hz
  apply Finset.card_le_one.mpr
  intro a ha b hb'
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp ha
  obtain ⟨h3,h4⟩ := Finset.mem_filter.mp hb'
  obtain ⟨h5,h6,_⟩ := Nat.mem_primeFactors.mp h1
  obtain ⟨h7,h8,_⟩ := Nat.mem_primeFactors.mp h3
  by_contra hne
  have hv := ((Nat.coprime_primes h5 h7).mpr hne).mul_dvd_of_dvd_of_dvd h6 h8
  have hw := quad_arity_cut (Nat.mul_pos h5.pos h7.pos) ((Nat.mul_le_mul h2 h4).trans_lt hy) hv
  rw [(Nat.perm_primeFactorsList_mul h5.ne_zero h7.ne_zero).length_eq,List.length_append,
    Nat.primeFactorsList_prime h5,Nat.primeFactorsList_prime h7,List.length_singleton] at hw
  norm_num at hw
  linarith only [hk,hz,hw]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
