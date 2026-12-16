import Goldbach.Research.LegendreNormExchange.NormDivision
import Goldbach.Research.LegendreNormExchange.NormPivot

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N p : ℕ} {k a b c d A B w : ℤ}

/-- Pull the two parent coordinate cuts through multiplication by a prime. -/
def exchangeRadius (N p : ℕ) (k a b : ℤ) :=
  (a.natAbs+(k*b).natAbs+b.natAbs)*N/p

def exchangeBox (N p : ℕ) (k a b : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  let r := (exchangeRadius N p k a b : ℤ)
  ({b,-b}:Finset ℤ) ×ˢ Icc (-r) r ×ˢ Icc (-r) r

theorem pivot_sign (h : normPivot p k a b) (hw : w ∈ ({b,-b}:Finset ℤ)) :
    normPivot p k a w ∧ w.natAbs=b.natAbs := by
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl <;> simp_all [normPivot]

theorem exchange_box (hp : p.Prime) (h : normPivot p k a b)
    (hw : w ∈ ({b,-b}:Finset ℤ)) (he : exchangeProduct k a w c d = (A,B))
    (ha : A.natAbs ≤ N) (hb : B.natAbs ≤ N) :
    (w,c,d) ∈ exchangeBox N p k a b := by
  obtain ⟨hv,hr⟩ := pivot_sign h hw
  obtain ⟨hc,hd⟩ := exchange_recover he
  have sep {v : ℤ} (ht : p*v.natAbs ≤ (a.natAbs+(k*b).natAbs+b.natAbs)*N) :
      v ∈ Icc (-(exchangeRadius N p k a b:ℤ)) (exchangeRadius N p k a b) := by
    rw [mem_Icc,←abs_le,←Int.natCast_natAbs,Int.ofNat_le,exchangeRadius,Nat.le_div_iff_mul_le hp.pos]
    rwa [mul_comm]
  refine mem_product.mpr ⟨hw,mem_product.mpr ⟨sep ?_,sep ?_⟩⟩
  · rw [←show (a^2+k*w^2).natAbs=p from hv,←Int.natAbs_mul,←hc]
    apply (Int.natAbs_add_le ..).trans
    rw [Int.natAbs_mul,Int.natAbs_mul (k*w),Int.natAbs_mul,hr,Int.natAbs_mul,add_mul,add_mul]
    exact (Nat.add_le_add (Nat.mul_le_mul_left _ ha) (Nat.mul_le_mul_left _ hb)).trans
      (Nat.le_add_right ..)
  rw [←show (a^2+k*w^2).natAbs=p from hv,←Int.natAbs_mul,←hd]
  apply (Int.natAbs_sub_le ..).trans
  rw [Int.natAbs_mul,Int.natAbs_mul,hr,add_mul,add_mul]
  exact Nat.add_le_add ((Nat.mul_le_mul_left _ hb).trans (Nat.le_add_right ..))
    (Nat.mul_le_mul_left _ ha)

theorem exchange_exclusive (hp : p.Prime) (hg : 3<p) (h : normPivot p k a b)
    (ha : ¬(p:ℤ) ∣ A)
    (h1 : (p:ℤ) ∣ a*B-b*A) (h2 : (p:ℤ) ∣ a*B-(-b)*A) : False := by
  have hz : (p:ℤ) ∣ 2*(b*A) := by
    rw [show 2*(b*A)=a*B-(-b)*A-(a*B-b*A) by ring]
    exact dvd_sub h2 h1
  have hf := Nat.prime_iff_prime_int.mp hp
  have h0 : ¬ (p:ℤ) ∣ 2 := by
    exact_mod_cast Nat.not_dvd_of_pos_of_lt Nat.zero_lt_two (show 2 < p by linarith)
  exact ha ((hf.dvd_or_dvd ((hf.dvd_or_dvd hz).resolve_left h0)).resolve_left (pivot_free hp h))

theorem exchange_unique {w' c' d' : ℤ} (hp : p.Prime) (hg : 3<p) (h : normPivot p k a b)
    (ha : ¬(p:ℤ) ∣ A) (hw : w ∈ ({b,-b}:Finset ℤ)) (hw' : w' ∈ ({b,-b}:Finset ℤ))
    (he : exchangeProduct k a w c d=(A,B))
    (he' : exchangeProduct k a w' c' d'=(A,B)) : (w,c,d)=(w',c',d') := by
  have hf := (pivot_sign h hw).1
  have heq : w=w' := by
    have h1 := (pivot_dvd hf).mpr (Dvd.intro d (exchange_recover he).2.symm)
    have h2 := (pivot_dvd (pivot_sign h hw').1).mpr (Dvd.intro d' (exchange_recover he').2.symm)
    simp only [mem_insert,mem_singleton] at hw hw'
    rcases hw with rfl|rfl <;> rcases hw' with rfl|rfl
    · rfl
    · exact False.elim (exchange_exclusive hp hg h ha h1 h2)
    · exact False.elim (exchange_exclusive hp hg h ha h2 h1)
    rfl
  subst w'
  obtain ⟨hc,hd⟩ := exchange_recover he
  obtain ⟨hc',hd'⟩ := exchange_recover he'
  have hc0 := mul_left_cancel₀ (pivot_nonzero hp hf) (hc.symm.trans hc')
  have hd0 := mul_left_cancel₀ (pivot_nonzero hp hf) (hd.symm.trans hd')
  rw [hc0,hd0]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
