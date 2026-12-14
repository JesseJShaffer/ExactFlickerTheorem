module

public import RiemannHypothesis.Research.PegBoard.Wheel210ChebyshevAndPartialSum

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.PegBoard
@[expose] public section
noncomputable section
open Finset Real Chebyshev LimitsAndBounds.GPFownershipRules

open ArithmeticFunction hiding log

def pos14 : List ℕ := [1,6,14,15,21]
def neg14 : List ℕ := [2,3,5,7,11,30,42,42,231]
def loUp : List ℕ := [13,17,23,71,101,103,137,191,221,311,353,463,551,641,761,851,971,1061,1271,1481,1691,1901]
def loDn : List ℕ := [10,22,35,88,100,126,176,210,220,310,385,430,520,640,726,850,935,1060,1180,1386,1650,1860,2080]
def hiUp : List ℕ := [13,17,19,29,73,107,109,139,193,197,229,283,409,619,829,919,1039,1249]
def hiDn : List ℕ := [10,20,33,84,110,120,175,200,230,242,450,660,830,924,1130]

def floors (t : ℕ) : List ℕ → ℕ
  | [] => 0
  | d::ds => t/d + floors t ds

def jumps (t : ℕ) : List ℕ → ℕ
  | [] => 0
  | d::ds => (if d.ble t then 1 else 0) + jumps t ds

def check14 (t : ℕ) : Bool :=
  let l := floors t pos14
  let r := floors t neg14
  (r + jumps t (1::loUp)).ble (l + jumps t loDn) &&
  (l + jumps t hiDn).ble (r + jumps t (1::hiUp)) &&
  r.ble l && l.ble (r+4)

theorem period14 (t : ℕ) :
    floors (2310+t) pos14 + floors t neg14 = floors (2310+t) neg14 + floors t pos14 := by
  have d (a b : ℕ) (h : a*b = 2310) (ha : 0 < a) : (2310+t)/a = t/a+b := by
    rw [add_comm, ← h, Nat.add_mul_div_left _ _ ha]
  simp only [pos14,neg14,floors]
  rw [d 1 2310 rfl (by norm_num),d 6 385 rfl (by norm_num),d 14 165 rfl (by norm_num),
    d 15 154 rfl (by norm_num),d 21 110 rfl (by norm_num),d 2 1155 rfl (by norm_num),
    d 3 770 rfl (by norm_num),d 5 462 rfl (by norm_num),d 7 330 rfl (by norm_num),
    d 11 210 rfl (by norm_num),d 30 77 rfl (by norm_num),d 42 55 rfl (by norm_num),
    d 231 10 rfl (by norm_num)]
  ring

theorem jumps_end (t : ℕ) (ds : List ℕ) (h : ds.all (fun d => d.ble 2310) = true) :
    jumps (2310+t) ds = ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.all_cons,Bool.and_eq_true,Nat.ble_eq] at h
    have ht : d.ble (2310+t) = true := by
      rw [Nat.ble_eq]; exact le_trans h.1 (Nat.le_add_right _ _)
    rw [jumps,ite_eq_left ht,ih h.2,List.length_cons,add_comm]

theorem grid14small : (List.range 42).all (fun i =>
    (List.range 55).all fun j => check14 (j+55*i)) = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))

theorem wheel2310_runs (t : ℕ) :
    floors t neg14 + jumps t (1::loUp) ≤ floors t pos14 + jumps t loDn ∧
    floors t pos14 + jumps t hiDn ≤ floors t neg14 + jumps t (1::hiUp) ∧
    floors t neg14 ≤ floors t pos14 ∧ floors t pos14 ≤ floors t neg14 + 4 := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : t < 2310
    · have h := List.all_eq_true.mp (List.all_eq_true.mp grid14small (t/55)
        (List.mem_range.mpr ((Nat.div_lt_iff_lt_mul (by norm_num)).mpr ht))) (t%55)
          (List.mem_range.mpr (Nat.mod_lt t (by norm_num)))
      rw [Nat.mod_add_div] at h
      simp only [check14,Bool.and_eq_true,Nat.ble_eq] at h
      exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt ht)
    obtain ⟨_,_,h₁,h₂⟩ := ih k (by linarith)
    rw [jumps_end k _ (by rfl),jumps_end k _ (by rfl),jumps_end k _ (by rfl),
        jumps_end k _ (by rfl)]
    change _ + 23 ≤ _ + 23 ∧ _ + 15 ≤ _ + 19 ∧ _
    have h := period14 k
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith

def logSheet (n : ℕ) (ds : List ℕ) := (ds.map (fact n)).sum
def psiSheet (n : ℕ) (ds : List ℕ) := (ds.map (axis n)).sum

theorem ledger_floors (n : ℕ) (ds : List ℕ) :
    ledger n (fun t => floors t ds) = logSheet n ds := by
  induction ds with
  | nil => simp [ledger,floors,logSheet]
  | cons d ds ih =>
    change _ = fact n d + logSheet n ds
    rw [fact,← ledger_fact,← ih]
    simp only [ledger,floors,Nat.cast_add,mul_add,sum_add_distrib]

theorem ledger_jumps (n : ℕ) (ds : List ℕ) (hd : ∀ d ∈ ds, 0 < d) :
    ledger n (fun t => jumps t ds) = psiSheet n ds := by
  induction ds with
  | nil => simp [ledger,jumps,psiSheet]
  | cons d ds ih =>
    change _ = axis n d + psiSheet n ds
    rw [axis,← ledger_cut n d (hd d (by simp)),← ih (fun _ h => hd _ (by simp [h]))]
    simp [ledger,jumps,cut,Nat.ble_eq,mul_add,sum_add_distrib,mul_ite]

theorem ledger_plus (n : ℕ) (a b c d : ℕ → ℕ)
    (h : ∀ t, a t + b t ≤ c t + d t) :
    ledger n (fun t => a t) + ledger n (fun t => b t) ≤
    ledger n (fun t => c t) + ledger n (fun t => d t) := by
  unfold ledger
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (by dsimp only; exact_mod_cast h (n/i)) vonMangoldt_nonneg

def balance14 (n : ℕ) := logSheet n pos14 - logSheet n neg14

theorem wheel2310_identity (n : ℕ) :
    (ψ (n:ℝ) + psiSheet n loUp - psiSheet n loDn ≤ balance14 n) ∧
    (balance14 n ≤ ψ (n:ℝ) + psiSheet n hiUp - psiSheet n hiDn) := by
  have l := ledger_plus n _ _ _ _ (fun t => (wheel2310_runs t).1)
  have u := ledger_plus n _ _ _ _ (fun t => (wheel2310_runs t).2.1)
  have pos (l : List ℕ) (h : l.all (Nat.ble 1) = true) : ∀ d ∈ l, 0 < d :=
    fun d hd => (Nat.ble_eq.mp (List.all_eq_true.mp h d hd))
  rw [ledger_floors,ledger_floors,ledger_jumps _ _ (pos _ (by rfl)),ledger_jumps _ _ (pos _ (by rfl))] at l u
  have one (ds) : psiSheet n (1::ds) = ψ (n:ℝ) + psiSheet n ds := by
    simp [psiSheet,axis]
  rw [one] at l u
  unfold balance14
  constructor <;> linarith

open Topologies.EuclideanFractionSignatures

/-- Evaluate the 14 factorial arguments on the native multiplicative ruler. -/
theorem sheet_factorial_anchor (n : ℕ) (ds : List ℕ) :
    logSheet n ds = (ds.map fun d => log (factorialAnchor.prod (n/d) : ℝ)).sum := by
  simp only [logSheet,factorialAnchor_prod]
  rfl

end
end
end ExactFlickerTheorem.Research.PegBoard
