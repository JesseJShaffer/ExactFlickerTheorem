import PowerSubsets
import PowerTip
import PowerGuard
import PowerSlope

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {x N p q : ℕ} {S : Finset ℕ}
variable {b : ℕ}

/-- The last odd rung 2j+1 reached by a whole block. -/
def oddHeight (N a : ℕ) := (Nat.log a (N*N+2*N) - 1) / 2

theorem odd_height_hit {j a : ℕ} (hj : 1 ≤ j) (ha : 1 < a)
    (hu : 0 < N*N+2*N) : j ≤ oddHeight N a ↔ a^(2*j+1) ≤ N*N+2*N := by
  rw [oddHeight,Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
  constructor
  · intro h
    have hm := Nat.sub_add_cancel (show 1 ≤ Nat.log a (N*N+2*N) from
      Nat.pos_of_ne_zero fun he => by rw [he] at h; simp at h; linarith)
    exact Nat.pow_le_of_le_log hu.ne' (by linarith only [h,hm])
  exact fun h => Nat.le_sub_of_add_le (by linarith only [Nat.le_log_of_pow_le ha h])

theorem odd_height_bound (hb : 1 ≤ b) (hx : x ∈ headRows N b)
    (hp : p ∈ primeDivisorSupport x) :
    oddHeight N (sourcePower x p) ≤ powerRungs N b := by
  have ha := source_power_gt hx hp
  have hu := (Nat.one_le_of_lt (mem_Ioc.mp (mem_filter.mp hx).1).1).trans
    (mem_Ioc.mp (mem_filter.mp hx).1).2
  refine Nat.div_le_div_right (Nat.sub_le_sub_right ?_ 1)
  exact Nat.le_log_of_pow_le (Nat.succ_lt_succ hb)
    ((Nat.pow_le_pow_left ha _).trans (Nat.pow_log_le_self _ (Nat.ne_of_gt hu)))

theorem block_extrema (hx : x ∈ shellSet N) (hw : 3 ≤ smallOmega x) :
    ∃ p ∈ primeDivisorSupport x, ∃ q ∈ primeDivisorSupport x,
      sourcePower x p ^ smallOmega x ≤ x ∧ N*N+2*N < sourcePower x q ^ smallOmega x := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
  have h1 := Nat.one_le_of_lt hl
  let F := primeDivisorSupport x
  let w := F.card
  have hw3 : 3 ≤ w := hw
  have hn := card_pos.mp (show 0 < F.card from lt_of_lt_of_le (by norm_num) hw3)
  obtain ⟨p,hp,hmin⟩ := exists_min_image F (sourcePower x) hn
  obtain ⟨q,hq,hmax⟩ := exists_max_image F (sourcePower x) hn
  let a := sourcePower x q
  have h4 : 4 ≤ a := by
    by_contra! he
    have ht : (Icc 2 3).card < F.card := by rw [Nat.card_Icc]; exact hw3
    obtain ⟨c,hc,d,hd,hne,heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to ht
      (f:=sourcePower x) (fun v hv => mem_Icc.mpr ⟨(source_power_born h1 hv).1,
        (hmax v hv).trans (Nat.le_of_lt_succ he)⟩)
    exact hne (distinct_power_values h1 hc hd heq)
  have hpq : sourcePower x p < a := by
    refine lt_of_le_of_ne (hmax p hp) ?_
    intro he
    have h (v : ℕ) (hv : v ∈ F) := le_antisymm (hmax v hv) ((hmin v hv).trans' he.ge)
    obtain ⟨c,hc,d,hd,hne⟩ := one_lt_card.mp (show 1 < F.card from lt_of_lt_of_le (by norm_num) hw3)
    exact hne (distinct_power_values h1 hc hd ((h _ hc).trans (h _ hd).symm))
  refine ⟨p,hp,q,hq,?_,?_⟩
  · change sourcePower x p ^ F.card ≤ x
    rw [←prod_const]
    exact (prod_le_prod hmin).trans (source_product_all h1).le
  have hr : sourceProduct x (F.erase p) ≤ a^(w-1) := calc
    _ ≤ ∏ _q ∈ F.erase p, a := prod_le_prod fun v hv => hmax v (mem_erase.mp hv).2
    _ = _ := by rw [prod_const,card_erase_of_mem hp]
  have hm : sourceProduct x (F.erase p)*sourcePower x p = x :=
    (prod_erase_mul F (sourcePower x) hp).trans (source_product_all h1)
  have htop : x + a^(w-1) ≤ a^w := calc
    _ ≤ a^(w-1) * sourcePower x p + a^(w-1) := add_le_add_left (hm.ge.trans
      (Nat.mul_le_mul_right _ hr)) _
    _ = a^(w-1) * (sourcePower x p + 1) := by ring
    _ ≤ a^(w-1) * a := Nat.mul_le_mul_left _ hpq
    _ = _ := by rw [←pow_succ,Nat.sub_add_cancel (by linarith)]
  have hg : 2*N ≤ a^(w-1) := by
    by_contra! he
    have : 4*(N*N) < (2*N)*(2*N) := calc
      _ < 4*x := Nat.mul_lt_mul_of_pos_left hl (by norm_num)
      _ ≤ a^(w-2) * a^w := Nat.mul_le_mul (h4.trans (Nat.le_pow (Nat.sub_pos_of_lt hw3)))
        ((Nat.le_add_right ..).trans htop)
      _ = a^(w-1)*a^(w-1) := by
        rw [←pow_add,←pow_add]
        congr 1
        have := Nat.sub_add_cancel (show 2 ≤ w by linarith)
        have := Nat.sub_add_cancel (show 1 ≤ w by linarith)
        linarith
      _ < _ := Nat.mul_self_lt_mul_self he
    nlinarith only [this]
  exact (add_lt_add_of_lt_of_le hl hg).trans_le htop


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
