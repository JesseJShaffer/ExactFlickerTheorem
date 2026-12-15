import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import LegendreClosure.KorialFTDMFilterBank

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset LegendreClosure.KorialFTDMFilterBank

def firstHits (A S : Finset ℕ) (M : ℕ) :=
  ∑ p ∈ S, min M (channelHitCount A p)

variable {A S X : Finset ℕ} {M N K : ℕ}

theorem first_hits_split (ha : A ⊆ X) (hs : S ⊆ gapPrimes 0 N) (M K : ℕ) :
    firstHits A S M ≤ K*M + ∑ p ∈ gapPrimes K N, channelHitCount X p := by
  unfold firstHits
  rw [← sum_filter_add_sum_filter_not S (· ≤ K)]
  apply Nat.add_le_add
  · have hsub : S.filter (· ≤ K) ⊆ Ioc 0 K := by
      intro p hp
      obtain ⟨hp,hk⟩ := mem_filter.mp hp
      exact mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp (hs hp)).1).1,hk⟩
    calc
      _ ≤ ∑ _p ∈ S.filter (· ≤ K), M := sum_le_sum fun _ _ => min_le_left ..
      _ = (S.filter (· ≤ K)).card * M := by rw [sum_const,smul_eq_mul]
      _ ≤ K*M := Nat.mul_le_mul_right _ (by simpa using card_le_card hsub)
  have ht : S.filter (¬ · ≤ K) ⊆ gapPrimes K N := by
    intro p hp
    obtain ⟨hp,hk⟩ := mem_filter.mp hp
    obtain ⟨hi,hp⟩ := mem_filter.mp (hs hp)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_not_ge hk,(mem_Ioc.mp hi).2⟩,hp⟩
  refine le_trans (sum_le_sum (g := fun p => channelHitCount X p) fun p _ =>
    (min_le_right ..).trans (card_le_card (filter_subset_filter _ ha))) ?_
  exact sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => Nat.zero_le _)

theorem first_hits_exact (X : Finset ℕ) (M : ℕ) :
    (X.filter fun x => (X.filter (· < x)).card < M).card = min M X.card := by
  induction X using Finset.induction_on_max with
  | empty => simp
  | @insert a X ha ih =>
    have h : a ∉ X := fun hh => (lt_irrefl a) (ha a hh)
    have he : X.filter (· < a) = X := filter_eq_self.mpr (fun x hx => ha x hx)
    have he' : (X.filter fun x => ((insert a X).filter (· < x)).card < M) =
        X.filter fun x => (X.filter (· < x)).card < M := by
      refine filter_congr fun x hx => ?_
      rw [filter_insert,ite_eq_right (not_lt.mpr (ha x hx).le)]
    rw [filter_insert,he',filter_insert,ite_eq_right (lt_irrefl _),he,card_insert_of_notMem h]
    split
    · rename_i ht
      rw [card_insert_of_notMem (fun hc => h (mem_filter.mp hc).1),ih,
        min_eq_right ht.le,min_eq_right ht]
    · rename_i ht
      rw [ih,min_eq_left (le_of_not_gt ht),min_eq_left ((le_of_not_gt ht).trans (Nat.le_succ _))]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
