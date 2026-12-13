module

public import InsidePrimeFrame
public import OddFiberSinglePrimeCap

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- A long pair missing the least label belongs to the smaller family.
If even the greatest partner falls short, all long pairs miss it. -/
theorem inside_avoid_least {S : Finset ℕ} {N q r : ℕ}
    (hr : ∀ p ∈ S, p ≤ r) (hqr : q*r ≤ N) :
    longFaces N 1 2 S ⊆ longFaces N 1 2 (S.erase q) := by
  intro t ht
  obtain ⟨ht,hb⟩ := Finset.mem_filter.mp ht
  obtain ⟨ha,hc⟩ := Finset.mem_powersetCard.mp ht
  have hn : q ∉ t := by
    intro h
    have hv : (t.erase q).card = 1 := by rw [Finset.card_erase_of_mem h,hc]
    obtain ⟨b,hb'⟩ := Finset.card_eq_one.mp hv
    have ht' : insert q {b} = t := by rw [← hb', Finset.insert_erase h]
    have hn : q ∉ ({b} : Finset ℕ) := by rw [← hb']; exact Finset.notMem_erase _ _
    have hm : b ∈ S := ha (by rw [← ht']; simp)
    rw [← ht',Finset.prod_insert hn,Finset.prod_singleton,one_mul] at hb
    exact hb.not_ge ((Nat.mul_le_mul_left q (hr b hm)).trans hqr)
  exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
    ⟨fun p hp => Finset.mem_erase.mpr ⟨fun h => hn (h ▸ hp),ha hp⟩,hc⟩,hb⟩

theorem inside_long_pairs {N : ℕ} {S : Finset ℕ} (hc : S.card = 5)
    (hl : N*N < ∏ p ∈ S, p) (hu : (∏ p ∈ S, p) < (N+1)*(N+1)) :
    shortLayer N 3 S = ((longFaces N 1 2 S).card : ℚ) := by
  have he := short_layer_mirror (i := 2) (j := 3) hc hl hu
  have hb := Finset.card_filter_add_card_filter_not (s := S.powersetCard 2)
    (fun t => (∏ p ∈ t, p) ≤ N)
  rw [Finset.card_powersetCard] at hb
  simp only [not_le] at hb
  have h : (interiorMiddle N 2 S).card + (longFaces N 1 2 S).card = S.card.choose 2 := by
    simpa only [interiorMiddle,longFaces,one_mul] using hb
  have h' : shortLayer N 2 S + ((longFaces N 1 2 S).card:ℚ) = (S.card.choose 2 : ℚ) := by
    unfold shortLayer
    exact_mod_cast h
  linarith only [he,h']

/-- Exactly the full four-edge star gives the positive quintet credit.
The witness is the product of the physical least and greatest sources. -/
theorem inside_quintet_star {S : Finset ℕ} {N J q r : ℕ}
    (hj : 3 ≤ J) (hc : S.card = 5) (hq : q ∈ S.erase r) (hr : r ∈ S)
    (hlo : ∀ p ∈ S, q ≤ p) (hhi : ∀ p ∈ S, p ≤ r) (hp : 1 ≤ q) (hn : r ≤ N)
    (hl : N*N < ∏ p ∈ S, p) (hu : (∏ p ∈ S, p) < (N+1)*(N+1)) :
    max (insideRead N J S) 0 = (if N < q*r then 2 else 0) ∧
      (shortLayer N 3 S = 4 ↔ N < q*r) := by
  have hqn := (Finset.mem_erase.mp hq).2
  have hm : ∀ p ∈ S, 0 < p ∧ p ≤ N :=
    fun p hs => ⟨hp.trans (hlo p hs),(hhi p hs).trans hn⟩
  have hval := (inside_quintet_credit hj hc (hp.trans ((hhi q hqn).trans hn)) hm hl hu).1
  by_cases h : N < q*r
  · have hev : Even (S.erase r).card := by
      rw [Finset.card_erase_of_mem hr,hc]
      exact ⟨2,rfl⟩
    have hv := odd_full_shadow_least_largest_unit_credit hr hq hp hn hev hl hu
      (fun p hs => hlo p (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).2) h
    have hv' := inside_rank_projection J (show S.Nonempty from ⟨r,hr⟩) hl hu
    have ht : insideTarget J 5 = 1 := ite_eq_left (by constructor <;> linarith)
    rw [hv,hc,ht] at hv'
    have h2 : insideRead N J S = 2 := by linarith only [hv']
    have h4 : shortLayer N 3 S = 4 := by linarith only [h2,hval]
    simp [h,h2,h4]
  · have sub := inside_avoid_least hhi (Nat.le_of_not_gt h)
    have he : (S.erase q).card = 4 := by rw [Finset.card_erase_of_mem hqn,hc]
    have hh : (∏ p ∈ S.erase q, p) < (N+1)*(N+1) :=
      lt_of_le_of_lt (Finset.prod_le_prod_of_subset_of_one_le (Finset.erase_subset _ _)
        (fun p hs _ => (hm p hs).1)) hu
    have ht := long_overlap_limit (j := 1) (by rw [he] : 2*(1+1) ≤ (S.erase q).card)
      (shell_long_overlap 2 (fun p hs => (hm p (Finset.mem_erase.mp hs).2).1) hh)
    have hl' := (Finset.card_le_card sub).trans ht
    rw [he,Nat.choose_one_right] at hl'
    have hh' : shortLayer N 3 S ≤ 3 := by
      rw [inside_long_pairs hc hl hu]
      exact_mod_cast (show (longFaces N 1 2 S).card ≤ 3 from hl')
    have hz : insideRead N J S ≤ 0 := by linarith only [hh',hval]
    rw [max_eq_right hz,ite_eq_right h]
    exact ⟨rfl,iff_of_false (by linarith) h⟩

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
