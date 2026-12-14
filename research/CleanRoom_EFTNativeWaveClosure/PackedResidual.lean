module

public import PackedInterior

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def packedRest (N J a b : ℕ) (l : Bool) (x : ℕ) : ℚ :=
  if packedScope N J a x then min (taperedDebit N N.factorial x) 0
  else conductorRest N J a b l x

theorem packed_residual_row {N J a b x : ℕ} (l : Bool)
    (hn : 0 < N) (hb : 2^b ≤ N) (hl : N*N < x) (hu : x < (N+1)*(N+1)) :
    taperedDebit N N.factorial x ≤ packedRest N J a b l x + packedPaid N J a x +
      (↑N.factorial:ℚ)*N*terminalPrice N (2^b) x + (↑N.factorial:ℚ)*N*conductorLate N l x := by
  unfold packedRest packedPaid
  split
  · have hz : (0:ℚ) ≤ ↑N.factorial*N := by positivity
    rw [min_add_max,add_zero]
    linarith only [mul_nonneg hz (terminal_nonneg N (2^b) x),mul_nonneg hz (conductor_late_pos N l x)]
  · rename_i h
    have he := conductor_residual_row (J:=J) (a:=a) l hn hb hl hu
    have hg : ¬repScope J a x := fun hg => h (Or.inl hg)
    rwa [repCharge,ite_eq_right hg] at he

theorem packed_positive_shape {N x J a b : ℕ} {l : Bool}
    (hn : 5757600 ≤ Nat.log 2 N) (hj : 5 ≤ J) (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (h : 0 < packedRest N J a b l x) :
    (slotTerminal N N x ∧ 2^b < x.minFac ∧ (l=true → x.minFac ≤ N/2^turnWidth N)) ∨
    ((∀ p ∈ x.primeFactors,p ≤ N) ∧ 6 ≤ x.primeFactors.card ∧
      (x.primeFactors.card ≤ J → Squarefree x ∧ Even x.primeFactors.card ∧ 2^a < x.minFac) ∧
      N < rayProduct x.primeFactors ∧ x ≤ (2^packedHeight x.primeFactors.card)^2*rayProduct x.primeFactors) := by
  have hn' : 0 < N := Nat.pos_of_ne_zero (fun h => by
    rw [h,Nat.log_zero_right] at hn; norm_num at hn)
  have hr : ¬packedScope N J a x := by
    intro he
    rw [packedRest,ite_eq_left he] at h
    exact h.not_ge (min_le_right _ _)
  rw [packedRest,ite_eq_right hr] at h
  have hs : ¬conductorScope N J a b l x := by
    intro he
    rw [conductorRest,ite_eq_left he] at h
    exact h.not_ge (min_le_right _ _)
  by_cases he : packedExterior N x
  · have hc : ¬ x.Prime := by
      intro hp
      have hz : sharpFrontierSources N x = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p h
        obtain ⟨hi,hp',hd,_⟩ := Finset.mem_filter.mp h
        have hev := (hp.eq_one_or_self_of_dvd p hd).resolve_left hp'.ne_one
        nlinarith [(Finset.mem_Icc.mp hi).2]
      simp [conductorRest,hs,taperedDebit,hz] at h
    have ht := packed_terminal hn' (by linarith) hl hu hc hr he
    refine Or.inl ⟨ht,?_,?_⟩
    · by_contra! hq
      obtain ⟨hi,hp⟩ := Finset.mem_filter.mp ht.1
      exact hs (Or.inr (Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hi).1,hq⟩,hp⟩,ht.2⟩))
    intro hL
    exact le_of_not_gt fun hq => hs (Or.inr (Or.inr ⟨hL,ht,hq⟩))
  obtain ⟨hk,hg⟩ := packed_inside_rank hj hn hl hr he
  exact Or.inr ⟨fun p hp => le_of_not_gt (fun hq => he ⟨p,hp,hq⟩),hk,hg,
    packed_radical_birth hn hl hu hr⟩


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
