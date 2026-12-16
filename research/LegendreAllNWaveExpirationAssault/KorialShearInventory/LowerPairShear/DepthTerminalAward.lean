import DepthTerminalPairs
import DepthPairBudget
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N b x p q : ℕ}

def rungAt (N b x : ℕ) : ℚ :=
  let S := (gapPrimes b N).filter (· ∣ x)
  ∑ i ∈ S, ∑ j ∈ S, rungPair N i j

def terminalAward (N b x : ℕ) : ℚ :=
  ∑ c ∈ terminalCells N b x, if N < c.1*c.2 then (2:ℚ) else 1

def terminalBonus (N b x : ℕ) := max 0 (terminalAward N b x - rungAt N b x)

theorem terminal_award_exact (hb : N < (b+1)^3) (hx : x ∈ headRows N b)
    (hc : (p,q) ∈ terminalCells N b x) :
    terminalAward N b x = if N < p*q then 2 else 1 := by
  have hs : terminalCells N b x = {(p,q)} := by
    apply Subset.antisymm
    · rw [← terminal_unique hb hx hc]
      exact filter_subset _ _
    exact singleton_subset_iff.mpr hc
  simp [terminalAward,hs]

/-- A cleared last factor removes both oriented fractions, including for
    internal triples with all three prime contributors under the square cut. -/
theorem terminal_replaces_fraction (hb : N < (b+1)^3) (hx : x ∈ headRows N b)
    (hc : (p,q) ∈ terminalCells N b x) :
    rungAt N b x = rungShare N p + rungShare N q := by
  let S := (gapPrimes b N).filter (· ∣ x)
  obtain ⟨hm,hlt,hpow,hd⟩ := mem_filter.mp (mem_filter.mp hc).1
  change p < q at hlt
  obtain ⟨hp,hq⟩ := mem_product.mp hm
  have hsp : p ∈ S := mem_filter.mpr ⟨hp,(dvd_mul_right p q).trans hd⟩
  have hsq : q ∈ S := mem_filter.mpr ⟨hq,(dvd_mul_left q p).trans hd⟩
  have go {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S) (h : i < j)
      (hpw : (i*j)^6 ≤ N^7) : (i,j) = (p,q) := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    obtain ⟨h3,h4⟩ := mem_filter.mp hj
    have hg := (Nat.coprime_primes (mem_filter.mp h1).2 (mem_filter.mp h3).2).mpr h.ne
    have he : (i,j) ∈ cutCells N b x := mem_filter.mpr
      ⟨mem_product.mpr ⟨h1,h3⟩,h,hpw,hg.mul_dvd_of_dvd_of_dvd h2 h4⟩
    rwa [terminal_unique hb hx hc,mem_singleton] at he
  have hpq : (p,q) ≠ (q,p) := fun h => hlt.ne (Prod.mk.inj h).1
  change (∑ i ∈ S, ∑ j ∈ S, rungPair N i j) = _
  rw [←sum_product']
  have hs : ({(p,q),(q,p)} : Finset (ℕ × ℕ)) ⊆ S ×ˢ S :=
    insert_subset (mem_product.mpr ⟨hsp,hsq⟩) (singleton_subset_iff.mpr (mem_product.mpr ⟨hsq,hsp⟩))
  rw [← sum_subset hs]
  · rw [sum_pair hpq]
    simp [rungPair,hlt.ne,hlt.ne',show (p*q)^6 ≤ N^7 from hpow,Nat.mul_comm q p]
  · rintro ⟨i,j⟩ hij hne
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    change rungPair N i j = 0
    unfold rungPair
    split
    · rename_i h
      rcases lt_or_gt_of_ne h.1 with hh|hh
      · exact (hne (mem_insert.mpr (Or.inl (go hi hj hh h.2)))).elim
      · have hq' := go hj hi hh (by rw [Nat.mul_comm]; exact h.2)
        exact (hne (mem_insert.mpr (Or.inr (mem_singleton.mpr
          (congrArg Prod.swap hq'))))).elim
    rfl

theorem terminal_award_bound (hb : N < (b+1)^3) (hx : x ∈ headRows N b) :
    1 + terminalAward N b x ≤
      (if x.Prime then (1:ℚ) else 0) + ((gapPrimes b N).filter (· ∣ x)).card := by
  rcases (terminalCells N b x).eq_empty_or_nonempty with h | ⟨⟨p,q⟩,hc⟩
  · simp only [terminalAward,h,sum_empty]
    exact (add_le_add_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => rung_pair_nonneg)
      1).trans (rung_row_bound hx)
  rw [terminal_award_exact hb hx hc]
  obtain ⟨he,hu,pu,hgate⟩ := terminal_prime hb hx hc
  obtain ⟨hm,hlt,_,hd⟩ := mem_filter.mp (mem_filter.mp hc).1
  obtain ⟨hp,hq⟩ := mem_product.mp hm
  change p < q at hlt
  let S := (gapPrimes b N).filter (· ∣ x)
  have hsp : p ∈ S := mem_filter.mpr ⟨hp,(dvd_mul_right p q).trans hd⟩
  have hsq : q ∈ S := mem_filter.mpr ⟨hq,(dvd_mul_left q p).trans hd⟩
  have h0 : (0:ℚ) ≤ (if x.Prime then 1 else 0) := by split <;> norm_num
  apply le_trans _ (le_add_of_nonneg_left h0)
  split
  · rename_i h
    let u := x/(p*q)
    have hbu := (mem_Ioc.mp (mem_filter.mp hq).1).1.trans hu
    have hsu : u ∈ S := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hbu,hgate.mp h⟩,pu⟩,he ▸ dvd_mul_left u (p*q)⟩
    have hs : ({p,q,u} : Finset ℕ) ⊆ S :=
      insert_subset hsp (insert_subset hsq (singleton_subset_iff.mpr hsu))
    have ha : ({p,q,u} : Finset ℕ).card = 3 := by
      simp [u,hlt.ne,hu.ne,(hlt.trans hu).ne]
    have hi := card_le_card hs
    rw [ha] at hi
    norm_num
    exact_mod_cast hi
  · have hs : ({p,q} : Finset ℕ) ⊆ S := insert_subset hsp (singleton_subset_iff.mpr hsq)
    have ha : ({p,q} : Finset ℕ).card = 2 := by simp [hlt.ne]
    have hi := card_le_card hs
    rw [ha] at hi
    norm_num
    exact_mod_cast hi

theorem terminal_row_bound (hb : N < (b+1)^3) (hx : x ∈ headRows N b) :
    1 + rungAt N b x + terminalBonus N b x ≤
      (if x.Prime then (1:ℚ) else 0) + ((gapPrimes b N).filter (· ∣ x)).card := by
  have h := terminal_award_bound hb hx
  rw [terminalBonus,add_max]
  exact max_le (by rw [add_zero]; exact rung_row_bound hx) (by linarith only [h])

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
