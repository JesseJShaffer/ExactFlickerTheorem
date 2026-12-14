module

public import Goldbach.Research.Park01Legendre942.Park01SymmetricPrimeBridgeAndMod24Lock
public import Goldbach.Research.Park01Legendre942.Park01ErdosPowerfulFilters
public import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
public import ExactSpecies.RSC_canonicalDefinitions
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.Nat.Nth

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.Park01Legendre942

@[expose] public section

open Finset Filter ExactSpecies.RSC_canonicalDefinitions

noncomputable section

theorem exists_2K_distinct_primes (K : ℕ) :
    ∃ p : Fin (2*K) → ℕ, (∀ i, (p i).Prime) ∧ Function.Injective p := by
  have inf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  exact ⟨fun j => Nat.nth Nat.Prime j.val,fun j => Nat.nth_mem_of_infinite inf j.val,
    fun _ _ h => Fin.ext (Nat.nth_injective inf h)⟩

def cubeScale (p : ℕ) : ℝ := Real.sqrt ((p:ℝ)^3)

theorem scale_pos {p : ℕ} (hp : p.Prime) : 0 < cubeScale p :=
  Real.sqrt_pos.mpr (pow_pos (by exact_mod_cast hp.pos) _)

/-- Twice the physical remainder, equal to twice the scale times the
fractional part of x / a. Unit bins give half-unit physical precision. -/
def doubleRem (a : ℝ) (x : ℕ) : ℝ := 2*((x:ℝ)-(⌊(x:ℝ)/a⌋₊:ℝ)*a)

theorem rem_band {a : ℝ} (ha : 0 < a) (x : ℕ) :
    0 ≤ doubleRem a x ∧ doubleRem a x < 2*a := by
  have l := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg (Nat.cast_nonneg x) ha.le))
  have u := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one ((x:ℝ)/a))
  unfold doubleRem
  constructor <;> linarith

theorem simultaneous_bins {m : ℕ} (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) (N₀ : ℕ) :
    ∃ x y : ℕ, y+N₀ < x ∧ ∀ i, ⌊doubleRem (a i) x⌋₊ = ⌊doubleRem (a i) y⌋₊ := by
  obtain ⟨Q,hQ⟩ := exists_nat_gt (∑ i, 2*a i)
  have bound (i : Fin m) : 2*a i < Q :=
    lt_of_le_of_lt (single_le_sum (f := fun j => 2*a j)
      (fun j _ => (mul_pos (by norm_num) (ha j)).le) (mem_univ i)) hQ
  let pos := fun j : Fin (Q^m+1) => j.val*(N₀+1)
  let cell : Fin (Q^m+1) → Fin m → Fin Q := fun j i =>
    ⟨⌊doubleRem (a i) (pos j)⌋₊, (Nat.floor_lt (rem_band (ha i) _).1).mpr
      ((rem_band (ha i) _).2.trans (bound i))⟩
  obtain ⟨j,k,hne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt cell
    (by rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
        exact Nat.lt_succ_self _)
  have step {i j : Fin (Q^m+1)} (lt : i < j) : pos i + N₀ < pos j := by
    have r := Nat.mul_le_mul_right (N₀+1) (show i.val+1 ≤ j.val from lt)
    unfold pos
    linarith
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨pos k,pos j,step h,fun i => congrArg Fin.val (congrFun e.symm i)⟩
  exact ⟨pos j,pos k,step h,fun i => congrArg Fin.val (congrFun e i)⟩

theorem bin_difference {x y : ℕ} {a : ℝ} (ha : 0 < a) (hl : y < x)
    (he : ⌊doubleRem a x⌋₊ = ⌊doubleRem a y⌋₊) :
    ∃ s : ℕ, 1 ≤ s ∧ |((x-y : ℕ):ℝ) - s*a| < 1/2 := by
  have f := Nat.floor_mono (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr hl.le : (y:ℝ) ≤ x) ha.le)
  let s := ⌊(x:ℝ)/a⌋₊ - ⌊(y:ℝ)/a⌋₊
  have e : 2*(((x-y : ℕ):ℝ)-s*a) = doubleRem a x - doubleRem a y := by
    unfold s doubleRem
    rw [Nat.cast_sub hl.le,Nat.cast_sub f]; ring
  have lo := Nat.floor_le (rem_band ha x).1
  have hi := Nat.lt_floor_add_one (doubleRem a x)
  rw [he] at lo hi
  have h : |((x-y : ℕ):ℝ)-s*a| < 1/2 := by
    rw [abs_lt]
    constructor <;> linarith only [e,lo,hi,Nat.floor_le (rem_band ha y).1,
      Nat.lt_floor_add_one (doubleRem a y)]
  refine ⟨s,Nat.pos_of_ne_zero ?_,h⟩
  intro hs
  have u : (1:ℝ) ≤ ((x-y : ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hl
  rw [hs,Nat.cast_zero,zero_mul,sub_zero,abs_of_pos (by linarith)] at h
  linarith

theorem aligned_shell {s p q : ℕ} (hq : 1 ≤ q)
    (h : |(q:ℝ)-s*cubeScale p| < 1/2) :
    s^2*p^3 ∈ Ico ((q-1)^2) ((q+1)^2) := by
  obtain ⟨l,u⟩ := abs_lt.mp h
  have a : (0:ℝ) ≤ ((q-1:ℕ):ℝ) := Nat.cast_nonneg _
  have b : ((q-1:ℕ):ℝ) < s*cubeScale p := by
    rw [Nat.cast_sub hq,Nat.cast_one]; linarith
  have c : s*cubeScale p < ((q+1:ℕ):ℝ) := by push_cast; linarith
  have left := pow_le_pow_left₀ a b.le 2
  have right := pow_lt_pow_left₀ c (a.trans b.le) (by norm_num : 2 ≠ 0)
  have sq : cubeScale p ^ 2 = (p:ℝ)^3 := Real.sq_sqrt (by positivity)
  rw [mul_pow,sq] at left right
  exact mem_Ico.mpr (by exact_mod_cast And.intro left right)

theorem dirichlet_simultaneous_cube_shell {K : ℕ} (p : Fin (2*K) → ℕ)
    (hp : ∀ j, (p j).Prime) (N₀ : ℕ) :
    ∃ q : ℕ, N₀ < q ∧ ∃ s : Fin (2*K) → ℕ, ∀ j,
      1 ≤ s j ∧ s j ^ 2 * (p j)^3 ∈ Ico ((q-1)^2) ((q+1)^2) := by
  obtain ⟨x,y,b,e⟩ := simultaneous_bins (fun i => cubeScale (p i))
    (fun i => scale_pos (hp i)) N₀
  have hl : y < x := by linarith
  have big : N₀ < x-y := by linarith [Nat.sub_add_cancel hl.le]
  choose s hs h using fun i => bin_difference (scale_pos (hp i)) hl (e i)
  exact ⟨x-y,big,s,fun i => ⟨hs i,aligned_shell (Nat.sub_pos_of_lt hl) (h i)⟩⟩
end

/-- The canonical RSC cube channel recovers the prime labelling each witness. -/
theorem witness_core {s p : ℕ} (hs : 1 ≤ s) (hp : p.Prime) :
    ∃ h : 1 ≤ s^2*p^3, (canonicalRSCOf h).C = p := by
  have g : Shape (s^2*p^3) s p := ⟨hs,hp.pos,hp.prime.squarefree,rfl⟩
  have t := Nat.mul_le_mul (Nat.one_le_pow 2 s hs) (Nat.one_le_pow 3 p hp.pos)
  exact ⟨t,(g.isCanonical t).1.symm⟩

theorem two_shell_count {q : ℕ} (hq : 1 ≤ q) :
    ((Ico ((q-1)^2) ((q+1)^2)).filter NatPowerful).card =
      erdos942H (q-1) + erdos942H q := by
  have a := Nat.pow_le_pow_left (Nat.sub_le q 1) 2
  have b := Nat.pow_le_pow_left (Nat.le_succ q) 2
  rw [← Ico_union_Ico_eq_Ico a b,filter_union,erdos942H,erdos942H,Nat.sub_add_cancel hq]
  apply card_union_of_disjoint
  refine disjoint_left.mpr fun x hx hy => ?_
  exact (mem_Ico.mp (mem_filter.mp hx).1).2.not_ge (mem_Ico.mp (mem_filter.mp hy).1).1

theorem two_shell_spike (K N₀ : ℕ) :
    ∃ q : ℕ, N₀ < q ∧ 2*K ≤ erdos942H (q-1) + erdos942H q := by
  obtain ⟨p,hp,hinj⟩ := exists_2K_distinct_primes K
  obtain ⟨q,hq,s,hs⟩ := dirichlet_simultaneous_cube_shell p hp N₀
  refine ⟨q,hq,?_⟩
  rw [← two_shell_count (Nat.zero_le _ |>.trans_lt hq)]
  let f (i : Fin (2*K)) := s i^2*p i^3
  have inj : Function.Injective f := by
    intro i j e
    exact hinj (powerful_cube_core_unique (hs i).1 (hs j).1
      (hp i).prime.squarefree (hp j).prime.squarefree e).1
  have count := card_le_card_of_injOn (s := univ)
    (t := (Ico ((q-1)^2) ((q+1)^2)).filter NatPowerful) f
    (fun i _ => mem_filter.mpr ⟨(hs i).2,powerful_doll _ _⟩) inj.injOn
  simpa only [card_univ,Fintype.card_fin] using count

theorem arbitrarily_late_shells (K N₀ : ℕ) : ∃ n ≥ N₀, K ≤ erdos942H n := by
  obtain ⟨q,hq,h⟩ := two_shell_spike K N₀
  by_cases h1 : K ≤ erdos942H q
  · exact ⟨q,hq.le,h1⟩
  exact ⟨q-1,Nat.le_sub_of_add_le hq,by linarith⟩

theorem erdos_942_variants_limsup :
    Filter.atTop.limsup (((fun (n : ℕ) ↦ (n : ℕ∞)) ∘ erdos942H)) = ⊤ := by
  by_contra he
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp he
  have l : ((m+1:ℕ) : ℕ∞) ≤ Filter.atTop.limsup (((fun (n : ℕ) ↦ (n : ℕ∞)) ∘ erdos942H)) := by
    refine le_limsup_of_frequently_le ?_
    apply frequently_atTop.mpr
    intro N₀
    obtain ⟨n,hn,hk⟩ := arbitrarily_late_shells (m+1) N₀
    exact ⟨n,hn,Nat.cast_le.mpr hk⟩
  rw [← hm] at l
  exact (Nat.not_succ_le_self m) (Nat.cast_le.mp l)

end
end ExactFlickerTheorem.Research.Park01Legendre942
