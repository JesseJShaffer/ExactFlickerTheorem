import Goldbach.Research.LegendreNormExchange.ExchangeBox
import Goldbach.Research.LegendreNormExchange.NormDivision
import Goldbach.Research.LegendreNormExchange.NormPivot
import Goldbach.Research.LegendreConicPairs.ArcMultiplicity
import Goldbach.Research.LegendreGammaCrossing.RailCells
import Goldbach.Research.LegendreGammaSigns.AffineSlope
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
variable {N p u x : ℕ} {k a b : ℤ}

def exchangeRead (k a : ℤ) (v : ℤ × ℤ × ℤ) :=
  exchangeProduct k a v.1 v.2.1 v.2.2

def exchangePoint (k a : ℤ) (v : ℤ × ℤ × ℤ) :=
  ((exchangeRead k a v).1.toNat,(exchangeRead k a v).2.toNat)

/-- Two orientations on a signed cofactor lattice. No primality test on u.
The cuts use the actual product vector and the full denominator. -/
def exchangeSlice (N p u : ℕ) (k a b : ℤ) :=
  (exchangeBox N p k a b).filter fun v =>
    (v.2.1^2+k*v.2.2^2).natAbs=u ∧
    0 ≤ (exchangeRead k a v).1 ∧ 0 ≤ (exchangeRead k a v).2 ∧
    railCell (p*u) (exchangePoint k a v).1 (exchangePoint k a v).2 ∧
    (p*u).Coprime (2*(exchangePoint k a v).1*(exchangePoint k a v).2)

theorem exchange_read_back {v : ℤ × ℤ × ℤ} (h : v ∈ exchangeSlice N p u k a b) :
    exchangeProduct k a v.1 v.2.1 v.2.2 =
      (((exchangePoint k a v).1:ℤ),((exchangePoint k a v).2:ℤ)) := by
  obtain ⟨_,_,h1,h2,_⟩ := mem_filter.mp h
  exact Prod.ext (Int.toNat_of_nonneg h1).symm (Int.toNat_of_nonneg h2).symm

theorem exchange_address_free (hp : p.Prime) {A B : ℕ}
    (h : (p*u).Coprime (2*A*B)) : ¬ (p:ℤ) ∣ (A:ℤ) := by
  have hm : (p*u).Coprime A := (Nat.coprime_mul_iff_right.mp
    (Nat.coprime_mul_iff_right.mp h).1).2
  exact fun h1 => hp.coprime_iff_not_dvd.mp (hm.of_dvd_left (dvd_mul_right p _))
    (Int.natCast_dvd_natCast.mp h1)

theorem exchange_slice_card (hp : p.Prime) (hg : 3<p)
    (hi : p*u ∈ shellSet N) (hk : railShift (p*u)=k) (h : normPivot p k a b) :
    (exchangeSlice N p u k a b).card=(fullCells N (p*u)).card := by
  apply card_bij (fun v _ => exchangePoint k a v)
  · intro v hv
    obtain ⟨_,_,_,_,hr,hc⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨(mem_rail_cells hi _).mpr hr,hc⟩
  · intro v hv w hw he
    have hw1 := (mem_product.mp (mem_filter.mp hw).1).1
    have hv1 := (mem_product.mp (mem_filter.mp hv).1).1
    have hf := exchange_address_free hp (mem_filter.mp hw).2.2.2.2.2
    have ht := exchange_read_back hv
    rw [he] at ht
    exact exchange_unique hp hg h hf hv1 hw1 ht (exchange_read_back hw)
  rintro ⟨A,B⟩ ht
  obtain ⟨hr,hu⟩ := mem_filter.mp ht
  have hc := (mem_rail_cells hi _).mp hr
  change railCell (p*u) A B at hc
  have hv := cell_signed_value hc
  rw [hk] at hv
  have hd : (p:ℤ) ∣ (A:ℤ)^2+k*B^2 := by rw [hv,Nat.cast_mul]; split <;> simp
  obtain ⟨w,hw,c,d,he⟩ := pivot_choice hp h hd
  obtain ⟨hA,hB⟩ := rail_cell_bounds hi hc
  have hq := exchange_box hp h hw he (by simpa using hA) (by simpa using hB)
  have hn : (c^2+k*d^2).natAbs=u := by
    have hf : (a^2+k*w^2).natAbs=p := (pivot_sign h hw).1
    have hm := congrArg Int.natAbs (exchange_norm he)
    rw [hv,Int.natAbs_mul,hf] at hm
    apply mul_left_cancel₀ hp.ne_zero
    split at hm <;> simpa only [Int.natAbs_neg,Int.natAbs_natCast] using hm.symm
  have h1 : exchangeRead k a (w,c,d)=((A:ℤ),(B:ℤ)) := he
  have h2 : exchangePoint k a (w,c,d)=(A,B) := by simp [exchangePoint,h1]
  refine ⟨(w,c,d),mem_filter.mpr ⟨hq,hn,?_,?_,?_,?_⟩,h2⟩
  · simp [h1]
  · simp [h1]
  · rw [h2]; exact hc
  rw [h2]; exact hu

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
