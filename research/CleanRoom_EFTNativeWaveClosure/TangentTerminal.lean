module

public import TangentCount

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def tangentLate (N x : ℕ) : Prop := slotTerminal N N x ∧ N/64<x.minFac

instance tangentLateTest (N x : ℕ) : Decidable (tangentLate N x) := by
  unfold tangentLate
  infer_instance

def tangentRow (x : ℕ) := (x.minFac,x/x.minFac)

theorem tangent_row_product (x : ℕ) : (tangentRow x).1*(tangentRow x).2=x :=
  Nat.mul_div_cancel' (Nat.minFac_dvd x)

theorem tangent_terminal_pair {N x : ℕ} (hn : 2≤N)
    (hl : N*N<x) (hu : x≤N*N+2*N) (ht : tangentLate N x) :
    tangentPair N (tangentRow x).1 (tangentRow x).2 := by
  obtain ⟨⟨hp,he,hq⟩,ha⟩ := ht
  obtain ⟨hi,hp'⟩ := Finset.mem_filter.mp hp
  have hb := (Finset.mem_Icc.mp hi).2
  have hd := tangent_row_product x
  have hk : N<64*x.minFac := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by norm_num : 0<64)).mp ha
  unfold tangentPair
  rw [hd]
  refine ⟨hp',hq,hk,hb,he,?_,hl,hu⟩
  have hy := Nat.mul_le_mul_right (tangentRow x).2 hk.le
  change N<64*(tangentRow x).1 at hk
  change N*(tangentRow x).2 ≤ 64*(tangentRow x).1*(tangentRow x).2 at hy
  rw [mul_assoc,hd] at hy
  apply le_of_mul_le_mul_left _ (show 0<N by linarith)
  linarith only [hy,hu,Nat.mul_le_mul_left N hn]

theorem tangent_terminal_count {N j : ℕ} (hj : 1≤j)
    (hn : 2^(j*192)≤N) {S : Finset ℕ}
    (h : ∀ x∈S,N*N<x ∧ x≤N*N+2*N ∧ tangentLate N x) :
    j^2*S.card ≤ 100000*N := by
  have hN : 2≤N := le_trans (by
    simpa using Nat.pow_le_pow_right (show 0<(2:ℕ) by norm_num) (by linarith : 1≤j*192)) hn
  have hi : Function.Injective tangentRow := fun x y eq => by
    rw [← tangent_row_product x,← tangent_row_product y,eq]
  rw [← Finset.card_image_of_injective S hi]
  apply tangent_pair_count hj hn
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  exact tangent_terminal_pair hN (h x hx).1 (h x hx).2.1 (h x hx).2.2

def tangentRest (N Q x : ℕ) :=
  let R := quadRelayRest N Q (N/64) x
  if tangentLate N x then min 0 R else R

theorem tangent_positive_shape {N Q x : ℕ} (hn : 64^3 ≤ N)
    (he : Q ≤ quadCover N) (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (hv : 0 < tangentRest N Q x) : 4 ≤ x.primeFactorsList.length := by
  by_cases ht : tangentLate N x
  · simp only [tangentRest,ite_eq_left ht] at hv
    exact False.elim (not_lt_of_ge (min_le_left _ _) hv)
  have hr : 0 < quadRelayRest N Q (N/64) x := by
    simpa only [tangentRest,ite_eq_right ht] using hv
  exact (quad_positive_shape hn he hl hu hr).resolve_left ht

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
