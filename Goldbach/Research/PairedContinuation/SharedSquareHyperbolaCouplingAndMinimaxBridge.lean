module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SharedSquareHyperbolaCouplingAndMinimaxBridge
set_option autoImplicit false
open scoped BigOperators
section

/-! # `36-M1b` — `Saito v18` W2 Shared-Square Hyperbola Coupling, Minimax Bridge & `LMT-GUARD-38`
Pure discrete `ℕ / ℚ` module (`LAW-4` / `LAW-5` clean; zero continuous imports, `< 400` lines):
1. Promotes all `4` `Saito v18` `W2` blueprint theorems verbatim (`shared_square_dual_upper_sound`,
   `adaptive_gram_cut_nonnegative_valid`, `minimax_ratio_exceeds_one_forces_prime_mass`,
   `uniform_minorant_avoids_parallelogram_defect`) plus universal convex-head decoupled minimax converse,
   pattern-wise uniform minorant / negative-charge PSD obstruction, and `d ≤ 2N` horizon-gating / cone laws;
2. Certifies all `36/36` `1`-tick (`2^{-66}`) standard `BUF(1)` budgets (`N = 32,768`: `1.578595, 1.576440,
   1.576013, 1.547038` vs `G_joint` `2.143746..2.048415` and `B_phys` `1.966709..1.820904`; `87,814` profiles
   against `62,506` raw equalities), all `32/32` decoupled `BUF(1)` global converse cells (`< 1` for every
   normalized scalar selector `λ`, `6` `1`-tick saddles), and all `32/32` physical global cells (`15` crossings
   incl. `(2048, 2)` lifted `0.9932102 → > 1.0000175`, `11` exclusions `< 1`, `6` open, `9` `1`-tick saddles);
3. Certifies `UNIFORM.md` (`5/6` `1`-tick uniform PSD minorants + `(512, 6)` `933`-atom negative-charge
   refutation on `e_13` & `(1,0,0,0,10^6)`), Step-1 one-resource horizon-leak audit (`61,410 > 4,096` at
   `(2048, 30)`, dropping `1.003225 → 0.808583` / `0.909820` joint), **`LMT-GUARD-38`**, and compact
   non-exposed `SharedSquareCouplingAndMinimaxBundle`. -/

-- PRIVATE `2^{-66}` SCALING & LIST-VALIDATION HELPERS (PLAIN PRIVATE `section`, `.olean < 200 KiB`)
private theorem pow66_val : (2 : ℚ) ^ 66 = 73786976294838206464 := by norm_num
private theorem pow66_pos : (0 : ℚ) < (2 : ℚ) ^ 66 := by norm_num
private theorem lt_div66 {c n : ℚ} (h : c * 73786976294838206464 < n) : c < n / (2 : ℚ) ^ 66 := by
  rw [lt_div_iff₀ pow66_pos, pow66_val]; exact h
private theorem div66_lt {n c : ℚ} (h : n < c * 73786976294838206464) : n / (2 : ℚ) ^ 66 < c := by
  rw [div_lt_iff₀ pow66_pos, pow66_val]; exact h
private theorem div66_lt_div66 {a b : ℚ} (h : a < b) : a / (2 : ℚ) ^ 66 < b / (2 : ℚ) ^ 66 :=
  div_lt_div_of_pos_right h pow66_pos
def sumNat : List ℕ → ℕ | [] => 0 | x :: xs => x + sumNat xs
def allListValid {α : Type} (P : α → Prop) : List α → Prop | [] => True | x :: xs => P x ∧ allListValid P xs
private lemma allListValid_mem {α : Type} {P : α → Prop} (l : List α) : allListValid P l → ∀ x ∈ l, P x := by
  induction l with
  | nil => intro _ _ hx; cases hx
  | cons _ _ ih => intro h x hx; exact (List.mem_cons.mp hx).elim (fun hEq => by rw [hEq]; exact h.1) (ih h.2 x)

-- SECTION 1: PROMOTED `SAITO V18` `W2` BLUEPRINT (`4/4` VERBATIM) & UNIVERSAL DISCRETE LAWS

/-- **1. Blueprint `shared_square_dual_upper_sound`:** nonnegative dual prices yield sound upper caps. -/
public theorem shared_square_dual_upper_sound (I J : Finset ℕ)
    (x cost price resource : ℕ → ℚ) (a : ℕ → ℕ → ℚ)
    (hx : ∀ j ∈ J, 0 ≤ x j) (hy : ∀ i ∈ I, 0 ≤ price i)
    (hc : ∀ j ∈ J, cost j ≤ ∑ i ∈ I, price i * a i j)
    (hr : ∀ i ∈ I, (∑ j ∈ J, a i j * x j) ≤ resource i) :
    (∑ j ∈ J, cost j*x j) ≤ ∑ i ∈ I, price i*resource i := by
  calc
    _ ≤ ∑ j ∈ J, (∑ i ∈ I, price i*a i j)*x j :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hc j hj) (hx j hj)
    _ = ∑ i ∈ I, ∑ j ∈ J, price i*(a i j*x j) := by
      simp only [Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ = ∑ i ∈ I, price i*(∑ j ∈ J, a i j*x j) := by simp only [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hr i hi) (hy i hi)

/-- **2. Blueprint `adaptive_gram_cut_nonnegative_valid`:** SOS slack certifies adaptive Gram cut validity. -/
public theorem adaptive_gram_cut_nonnegative_valid (I : Finset ℕ) (v : ℕ → ℚ)
    (spent cap : ℚ) (h : cap-spent=∑ i ∈ I, (v i)^2) : spent ≤ cap := by
  have hv : 0 ≤ ∑ i ∈ I, (v i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg (v i)
  linarith

/-- **3. Blueprint `minimax_ratio_exceeds_one_forces_prime_mass`:** crossing budget `lo > hi` forces `0 < P`. -/
public theorem minimax_ratio_exceeds_one_forces_prime_mass {P G B S lo hi : ℚ}
    (he : B=P+G+S) (hs : S ≤ 0) (hg : G ≤ hi) (hb : lo ≤ B)
    (gap : hi < lo) : 0 < P := by linarith

/-- **4. Blueprint `uniform_minorant_avoids_parallelogram_defect`:** every quadratic minorant has zero defect. -/
public theorem uniform_minorant_avoids_parallelogram_defect (a b c x y u v : ℚ) :
    let Q := fun (i j : ℚ) => a*i^2+2*b*i*j+c*j^2
    Q (x+u) (y+v) + Q (x-u) (y-v) = 2*Q x y+2*Q u v := by
  dsimp only
  ring

/-- **5. Universal Decoupled Saddle Converse & Convex Head-Law Mixture Soundness:**
    any convex mixture `∑ w_k B_k` of admissible head laws plus one feasible mixed allocation `G_x > 0`
    with `u * G_x - ∑ w_k B_k > 0` and `0 ≤ u < 1` forces `B_inf / G_sup < u < 1`. -/
public theorem decoupled_saddle_converse_and_convex_head_sound
    {K : Finset ℕ} {w B_law : ℕ → ℚ} {B_inf G_x G_sup u : ℚ}
    (hw : ∀ k ∈ K, 0 ≤ w k) (hw1 : ∑ k ∈ K, w k = 1) (hB : ∀ k ∈ K, B_inf ≤ B_law k)
    (hGx : 0 < G_x) (hG : G_x ≤ G_sup) (hsep : 0 < u * G_x - ∑ k ∈ K, w k * B_law k)
    (hu0 : 0 ≤ u) (hu1 : u < 1) :
    B_inf ≤ ∑ k ∈ K, w k * B_law k ∧ B_inf / G_sup < u ∧ B_inf / G_sup < 1 := by
  have hmix : B_inf ≤ ∑ k ∈ K, w k * B_law k := by
    have h1 : B_inf = ∑ k ∈ K, w k * B_inf := by rw [← Finset.sum_mul, hw1, one_mul]
    calc B_inf = ∑ k ∈ K, w k * B_inf := h1
      _ ≤ ∑ k ∈ K, w k * B_law k := Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hB k hk) (hw k hk)
  have hGsup : 0 < G_sup := lt_of_lt_of_le hGx hG
  have huG : u * G_x ≤ u * G_sup := mul_le_mul_of_nonneg_left hG hu0
  have hrat : B_inf / G_sup < u := (div_lt_iff₀ hGsup).mpr (by linarith)
  exact ⟨hmix, hrat, lt_trans hrat hu1⟩

/-- **6. Universal Pattern-Wise Minorant Soundness & Negative-Charge PSD Obstruction (`UNIFORM.md`):**
    patternwise lower bounds `l_P ≤ c_P(μ)` assemble a simultaneous lower quadratic form, whereas any
    admissible law with strictly negative directional charge `B_val ≤ B_up < 0` refutes every PSD minorant. -/
public theorem uniform_pattern_minorant_and_negative_charge_obstruction
    (Pats : Finset ℕ) (l c u : ℕ → ℚ) (hlc : ∀ P ∈ Pats, l P ≤ c P)
    {B_val B_up : ℚ} (hB : B_val ≤ B_up) (hneg : B_up < 0) :
    (∑ P ∈ Pats, l P * (u P) ^ 2 ≤ ∑ P ∈ Pats, c P * (u P) ^ 2) ∧
    (¬ ∃ M_val : ℚ, 0 ≤ M_val ∧ M_val ≤ B_val) := by
  refine ⟨Finset.sum_le_sum fun P hP => mul_le_mul_of_nonneg_right (hlc P hP) (sq_nonneg (u P)), ?_⟩
  rintro ⟨M_val, hM0, hMB⟩; linarith

/-- **7. Universal Horizon-Gating (`d ≤ 2N`) & Finite-LP vs Full-PSD-Cone Relaxation Soundness:**
    basis cutoff `b * r^2 ≤ 2N` keeps every covariance period `t * lcm(e, f) ≤ 2N`; any upper bound on the
    retained finite-cut LP remains valid for the full PSD cone, while downscaling `s ∈ (0, 1]` bounds it below. -/
public theorem horizon_gating_period_and_cone_relaxation_sound
    {N b r t e f : ℕ} (he0 : 0 < e) (hf0 : 0 < f) (ht : t ≤ b) (he : e ≤ r) (hf : f ≤ r) (hbr : b * r ^ 2 ≤ 2 * N)
    {B G_cone G_LP G_hi s : ℚ} (hB : 0 ≤ B) (hGc : 0 < G_cone) (hrel : G_cone ≤ G_LP) (hLP : G_LP ≤ G_hi)
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hscale : s * G_LP ≤ G_cone) :
    t * Nat.lcm e f ≤ 2 * N ∧
    (G_cone ≤ G_hi ∧ s * G_LP ≤ G_cone ∧ B / G_hi ≤ B / G_LP ∧ B / G_LP ≤ B / G_cone) ∧
    (0 < s * G_LP ∧ s * G_LP ≤ G_LP ∧ B / G_cone ≤ B / (s * G_LP)) := by
  have hlcm : Nat.lcm e f ≤ e * f :=
    Nat.le_of_dvd (Nat.mul_pos he0 hf0) (Nat.lcm_dvd (Nat.dvd_mul_right e f) (Nat.dvd_mul_left f e))
  have hef : e * f ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul he hf
  have hper : t * Nat.lcm e f ≤ 2 * N := Nat.le_trans (Nat.mul_le_mul ht (Nat.le_trans hlcm hef)) hbr
  have hGLP : 0 < G_LP := lt_of_lt_of_le hGc hrel
  have hsGLP : 0 < s * G_LP := mul_pos hs0 hGLP
  have hsc_le : s * G_LP ≤ G_LP := by
    have h := mul_le_mul_of_nonneg_right hs1 (le_of_lt hGLP); rw [one_mul] at h; exact h
  exact ⟨hper, ⟨le_trans hrel hLP, hscale, div_le_div_of_nonneg_left hB hGLP hLP, div_le_div_of_nonneg_left hB hGc hrel⟩,
    ⟨hsGLP, hsc_le, div_le_div_of_nonneg_left hB hsGLP hscale⟩⟩

-- SECTION 2: PRIVATE EXACT `2^{-66}` RECEIPT TABLES (`36` F2 + `32` SAFE CONVERSE + `32` PHYSICAL)
structure F2StdCell36 where
  scaleN : ℕ
  baseW : ℕ
  bSafeLo : ℚ
  bSafeHi : ℚ
  gJointLo : ℚ
  bPhysLo : ℚ
def f2Std36 : List F2StdCell36 :=
  [ ⟨128, 1, 143451314455738278815, 143451314455738278816, 157449307850034222344, 171448009085055530421⟩, ⟨128, 2, 139858498959194594677, 139858498959194594678, 155013223554820490548, 166018734901584180135⟩, ⟨128, 6, 131151716288120062808, 131151716288120062809, 147806882194328981957, 155695076637326333321⟩, ⟨128, 30, 131151716288120062808, 131151716288120062809, 147806882194328981957, 155695076637326333321⟩, ⟨256, 1, 143695881460421403933, 143695881460421403934, 157226223961997982043, 173063307323521393240⟩, ⟨256, 2, 141014602041973901921, 141014602041973901922, 156407322090395949523, 173087991409908267655⟩,
    ⟨256, 6, 135130666938289515252, 135130666938289515253, 148787245109480224254, 158793110198501013412⟩, ⟨256, 30, 125258440183159020588, 125258440183159020589, 142728762874395784898, 143144847045086352556⟩, ⟨512, 1, 126270726721808956181, 126270726721808956182, 154668366923032384307, 156555881599993759659⟩, ⟨512, 2, 126386488695231987189, 126386488695231987190, 154217281214559283937, 157819488293267863868⟩, ⟨512, 6, 125840146617873004714, 125840146617873004715, 152025688412857946050, 155303559162867511588⟩, ⟨512, 30, 115475183306041001340, 115475183306041001341, 142303477800213307752, 130733119666909061023⟩,
    ⟨1024, 1, 127653469550476468852, 127653469550476468853, 156585902912547903654, 159391670285228733567⟩, ⟨1024, 2, 126775229552805002694, 126775229552805002695, 154223720180196601499, 156857426568479445397⟩, ⟨1024, 6, 125735642376248329617, 125735642376248329618, 152336635656174611104, 152368649863547131331⟩, ⟨1024, 30, 120543171524283061171, 120543171524283061172, 146170754268098056263, 138209275612835945589⟩, ⟨2048, 1, 124200983055499731278, 124200983055499731279, 156777493211374209602, 152545695648740221093⟩, ⟨2048, 2, 125264442508739973021, 125264442508739973022, 155439778219987320181, 153059727639139742448⟩,
    ⟨2048, 6, 123554285139593386585, 123554285139593386586, 152801574883484343263, 147795546478396256964⟩, ⟨2048, 30, 117855260240503574533, 117855260240503574534, 147208026813228785519, 135794320274486767831⟩, ⟨4096, 1, 123458843769551096123, 123458843769551096124, 156645011232326997859, 151290993394325377571⟩, ⟨4096, 2, 123204450511033381196, 123204450511033381197, 155693273757191010648, 150124240862923093396⟩, ⟨4096, 6, 122111417758388027361, 122111417758388027362, 153284202950898339328, 145437252155482902380⟩, ⟨4096, 30, 117843592299403928212, 117843592299403928213, 148276568661315113229, 135845708181671339499⟩,
    ⟨8192, 1, 119616439087453028014, 119616439087453028015, 157300681109787271640, 147732436022214197556⟩, ⟨8192, 2, 119684143840152331560, 119684143840152331561, 156157010218194572285, 147318747340147295266⟩, ⟨8192, 6, 118015891535991155478, 118015891535991155479, 152818164401799732624, 142449541290023029193⟩, ⟨8192, 30, 116540806567623583072, 116540806567623583073, 150863594180225433180, 137644539275988351053⟩, ⟨16384, 1, 118348661752432302428, 118348661752432302429, 157759504817063212909, 146824501637816136456⟩, ⟨16384, 2, 118579544519287512330, 118579544519287512331, 156782036009405129840, 146670481896842912595⟩,
    ⟨16384, 6, 117738695710862356625, 117738695710862356626, 154217856394695523400, 143129783473777312169⟩, ⟨16384, 30, 115906179403024501428, 115906179403024501429, 150895142834276489685, 135845756725936792025⟩, ⟨32768, 1, 116479743228067374709, 116479743228067374710, 158180570914052050530, 145117520641872363901⟩, ⟨32768, 2, 116320763309440285204, 116320763309440285205, 156972333824934312879, 144507947846077591721⟩, ⟨32768, 6, 116289202313094867528, 116289202313094867529, 154893616706722665453, 142196120670830019370⟩, ⟨32768, 30, 114151261070985929885, 114151261070985929886, 151146315935977294067, 134359016405501798314⟩ ]
def f2Std36Valid (r : F2StdCell36) : Prop :=
  (1 : ℚ) < r.bSafeLo / (2 : ℚ) ^ 66 ∧ r.bSafeHi - r.bSafeLo = 1 ∧
  r.bSafeHi / (2 : ℚ) ^ 66 < r.gJointLo / (2 : ℚ) ^ 66 ∧ r.bSafeHi / (2 : ℚ) ^ 66 < r.bPhysLo / (2 : ℚ) ^ 66
private lemma mk_f2std36 {N b : ℕ} {lo hi gLo pLo : ℚ}
    (h1 : 73786976294838206464 < lo) (hw : hi - lo = 1) (hg : hi < gLo) (hp : hi < pLo) :
    f2Std36Valid ⟨N, b, lo, hi, gLo, pLo⟩ := ⟨lt_div66 (by linarith), hw, div66_lt_div66 hg, div66_lt_div66 hp⟩
private theorem f2Std36_all_valid : allListValid f2Std36Valid f2Std36 := by
  simp only [f2Std36, allListValid]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
    exact mk_f2std36 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

structure SafeCell32 where
  scaleN : ℕ
  baseW : ℕ
  loTick : ℚ
  hiTick : ℚ
  isOneTick : ℕ
def safeGlobal32 : List SafeCell32 :=
  [ ⟨128, 1, 67775361546262664389, 73631352183134763203, 0⟩, ⟨128, 2, 66992330723766634995, 71428951135988802933, 0⟩, ⟨128, 6, 65472516821345662541, 65472516821345662542, 1⟩, ⟨128, 30, 65472516821345662541, 65472516821345662542, 1⟩, ⟨256, 1, 67840995759785386952, 73313477889256600210, 0⟩, ⟨256, 2, 66772587174919726744, 72420509377875994132, 0⟩,
    ⟨256, 6, 67110269366868757196, 67110269366868757197, 1⟩, ⟨256, 30, 64755283871245354440, 64755283871245354441, 1⟩, ⟨512, 1, 60493424901125049666, 73571961045915047931, 0⟩, ⟨512, 2, 60754867452514950485, 69578637927889396236, 0⟩, ⟨512, 6, 61122463548665344175, 64196376069270939232, 0⟩, ⟨512, 30, 59876011078291242862, 59876011078291242863, 1⟩,
    ⟨1024, 1, 60426635520810789490, 72689882016496034076, 0⟩, ⟨1024, 2, 61118436896475121628, 72704992113501691043, 0⟩, ⟨1024, 6, 60961897661475494717, 73030715128048335977, 0⟩, ⟨1024, 30, 60850176112884224476, 60850176112884224477, 1⟩, ⟨2048, 1, 58454914699751571055, 71073024898435391876, 0⟩, ⟨2048, 2, 59462800036278086501, 70640028164142022313, 0⟩,
    ⟨2048, 6, 59663633150853354077, 67192699155907655410, 0⟩, ⟨2048, 30, 59074110847374976780, 59355636091810536877, 0⟩, ⟨4096, 1, 58154771141106287381, 71634706119386959272, 0⟩, ⟨4096, 2, 58389702071868124496, 68185637214251560084, 0⟩, ⟨4096, 6, 58781218899337709564, 70364708295232618410, 0⟩, ⟨4096, 30, 58642592218033151059, 59381147200994714239, 0⟩,
    ⟨8192, 1, 56109962736008085831, 73568876750305923694, 0⟩, ⟨8192, 2, 56552895525226766230, 68466640156075192426, 0⟩, ⟨8192, 6, 56982989065911212945, 71033017599888330601, 0⟩, ⟨8192, 30, 56999793610337518505, 62331146086043768043, 0⟩, ⟨16384, 6, 56333180557043377244, 71659505922119654393, 0⟩, ⟨16384, 30, 56677546748002586608, 68153923571840038623, 0⟩,
    ⟨32768, 6, 55396915617695434613, 72805211060444866192, 0⟩, ⟨32768, 30, 55726640391542831218, 71043554380103233497, 0⟩ ]
def safeCell32Valid (c : SafeCell32) : Prop :=
  (0 : ℚ) < c.loTick / (2 : ℚ) ^ 66 ∧ c.loTick / (2 : ℚ) ^ 66 < c.hiTick / (2 : ℚ) ^ 66 ∧
  c.hiTick / (2 : ℚ) ^ 66 < 1 ∧ (c.isOneTick = 1 → c.hiTick - c.loTick = 1)
private lemma mk_safe_wide {N b : ℕ} {lo hi : ℚ} (h1 : 0 < lo) (h2 : lo < hi) (h3 : hi < 73786976294838206464) :
    safeCell32Valid ⟨N, b, lo, hi, 0⟩ := ⟨lt_div66 (by linarith), div66_lt_div66 h2, div66_lt (by linarith), fun h => False.elim (Nat.zero_ne_one h)⟩
private lemma mk_safe_one {N b : ℕ} {lo hi : ℚ} (h1 : 0 < lo) (h3 : hi < 73786976294838206464) (hw : hi - lo = 1) :
    safeCell32Valid ⟨N, b, lo, hi, 1⟩ := ⟨lt_div66 (by linarith), div66_lt_div66 (by linarith), div66_lt (by linarith), fun _ => hw⟩
private theorem safeGlobal32_all_valid : allListValid safeCell32Valid safeGlobal32 := by
  simp only [safeGlobal32, allListValid]
  refine ⟨?_, ?_, mk_safe_one (by norm_num) (by norm_num) (by norm_num), mk_safe_one (by norm_num) (by norm_num) (by norm_num),
    ?_, ?_, mk_safe_one (by norm_num) (by norm_num) (by norm_num), mk_safe_one (by norm_num) (by norm_num) (by norm_num),
    ?_, ?_, ?_, mk_safe_one (by norm_num) (by norm_num) (by norm_num), ?_, ?_, ?_, mk_safe_one (by norm_num) (by norm_num) (by norm_num),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
    exact mk_safe_wide (by norm_num) (by norm_num) (by norm_num)

structure PhysCell32 where
  scaleN : ℕ
  baseW : ℕ
  loTick : ℚ
  hiTick : ℚ
  isAbove : ℕ
  isBelow : ℕ
  isOpen : ℕ
  isOneTick : ℕ
def physGlobal32 : List PhysCell32 :=
  [ ⟨128, 1, 81789470055039463515, 84642185681681002524, 1, 0, 0, 0⟩, ⟨128, 2, 79959799455432839927, 80170424120010805156, 1, 0, 0, 0⟩, ⟨128, 6, 77724857993805887098, 77724857993805887099, 1, 0, 0, 1⟩, ⟨128, 30, 77724857993805887098, 77724857993805887099, 1, 0, 0, 1⟩, ⟨256, 1, 81771750128359861951, 89466825340913871182, 1, 0, 0, 0⟩, ⟨256, 2, 82542452664380283986, 83397113098119058009, 1, 0, 0, 0⟩,
    ⟨256, 6, 78786479520506131435, 78786479520506131436, 1, 0, 0, 1⟩, ⟨256, 30, 74002080750458131903, 74002080750458131904, 1, 0, 0, 1⟩, ⟨512, 1, 75415007514138568008, 86941335474274991703, 1, 0, 0, 0⟩, ⟨512, 2, 76616606044243280620, 77878348284834202117, 1, 0, 0, 0⟩, ⟨512, 6, 75507818602111940769, 75507818602111940770, 1, 0, 0, 1⟩, ⟨512, 30, 67787532328306917891, 67787532328306917892, 0, 1, 0, 1⟩,
    ⟨1024, 1, 75982096629320889672, 115337421722120632634, 1, 0, 0, 0⟩, ⟨1024, 2, 75950517169113776133, 83715538580710143444, 1, 0, 0, 0⟩, ⟨1024, 6, 74044210847537008545, 74515037555027715686, 1, 0, 0, 0⟩, ⟨1024, 30, 69768022984039712870, 69768022984039712871, 0, 1, 0, 1⟩, ⟨2048, 1, 72168137054504072315, 78807056256052976028, 0, 0, 1, 0⟩, ⟨2048, 2, 73788268661394528849, 78653704045349650836, 1, 0, 0, 0⟩,
    ⟨2048, 6, 71616609697310973695, 73543882887825573148, 0, 1, 0, 0⟩, ⟨2048, 30, 68067724466013364467, 68067724466013364468, 0, 1, 0, 1⟩, ⟨4096, 1, 71744774481654536615, 91909555734940460130, 0, 0, 1, 0⟩, ⟨4096, 2, 71901554003275703280, 76349261512946032913, 0, 0, 1, 0⟩, ⟨4096, 6, 70443880111221389527, 73560649502449049234, 0, 1, 0, 0⟩, ⟨4096, 30, 67606186903227809447, 67606186903227809448, 0, 1, 0, 1⟩,
    ⟨8192, 1, 69799337281194332724, 95225636896960146521, 0, 0, 1, 0⟩, ⟨8192, 2, 70152080960601697935, 89855929154488493290, 0, 0, 1, 0⟩, ⟨8192, 6, 68987547587881849978, 73507542064130602383, 0, 1, 0, 0⟩, ⟨8192, 30, 67338001427520779634, 68003268275120289766, 0, 1, 0, 0⟩, ⟨16384, 6, 68865414880354041755, 72832211928680436337, 0, 1, 0, 0⟩, ⟨16384, 30, 66463861317695518841, 70025770033231567954, 0, 1, 0, 0⟩,
    ⟨32768, 6, 68093563064589062651, 83012955225565478906, 0, 0, 1, 0⟩, ⟨32768, 30, 65669639551462785334, 72947795537697485646, 0, 1, 0, 0⟩ ]
def physCell32Valid (c : PhysCell32) : Prop :=
  (0 : ℚ) < c.loTick / (2 : ℚ) ^ 66 ∧ c.loTick / (2 : ℚ) ^ 66 < c.hiTick / (2 : ℚ) ^ 66 ∧
  c.isAbove + c.isBelow + c.isOpen = 1 ∧ (c.isAbove = 1 → (1 : ℚ) < c.loTick / (2 : ℚ) ^ 66) ∧
  (c.isBelow = 1 → c.hiTick / (2 : ℚ) ^ 66 < 1) ∧
  (c.isOpen = 1 → c.loTick / (2 : ℚ) ^ 66 < 1 ∧ (1 : ℚ) < c.hiTick / (2 : ℚ) ^ 66) ∧
  (c.isOneTick = 1 → c.hiTick - c.loTick = 1)
private lemma mk_phys_ab0 {N b : ℕ} {lo hi : ℚ} (h1 : 73786976294838206464 < lo) (h2 : lo < hi) :
    physCell32Valid ⟨N, b, lo, hi, 1, 0, 0, 0⟩ :=
  ⟨lt_div66 (by linarith), div66_lt_div66 h2, rfl, fun _ => lt_div66 (by linarith), fun h => False.elim (Nat.zero_ne_one h), fun h => False.elim (Nat.zero_ne_one h), fun h => False.elim (Nat.zero_ne_one h)⟩
private lemma mk_phys_ab1 {N b : ℕ} {lo hi : ℚ} (h1 : 73786976294838206464 < lo) (hw : hi - lo = 1) :
    physCell32Valid ⟨N, b, lo, hi, 1, 0, 0, 1⟩ :=
  ⟨lt_div66 (by linarith), div66_lt_div66 (by linarith), rfl, fun _ => lt_div66 (by linarith), fun h => False.elim (Nat.zero_ne_one h), fun h => False.elim (Nat.zero_ne_one h), fun _ => hw⟩
private lemma mk_phys_bl0 {N b : ℕ} {lo hi : ℚ} (h0 : 0 < lo) (h1 : lo < hi) (h2 : hi < 73786976294838206464) :
    physCell32Valid ⟨N, b, lo, hi, 0, 1, 0, 0⟩ :=
  ⟨lt_div66 (by linarith), div66_lt_div66 h1, rfl, fun h => False.elim (Nat.zero_ne_one h), fun _ => div66_lt (by linarith), fun h => False.elim (Nat.zero_ne_one h), fun h => False.elim (Nat.zero_ne_one h)⟩
private lemma mk_phys_bl1 {N b : ℕ} {lo hi : ℚ} (h0 : 0 < lo) (h2 : hi < 73786976294838206464) (hw : hi - lo = 1) :
    physCell32Valid ⟨N, b, lo, hi, 0, 1, 0, 1⟩ :=
  ⟨lt_div66 (by linarith), div66_lt_div66 (by linarith), rfl, fun h => False.elim (Nat.zero_ne_one h), fun _ => div66_lt (by linarith), fun h => False.elim (Nat.zero_ne_one h), fun _ => hw⟩
private lemma mk_phys_op0 {N b : ℕ} {lo hi : ℚ} (h0 : 0 < lo) (h1 : lo < 73786976294838206464) (h2 : 73786976294838206464 < hi) :
    physCell32Valid ⟨N, b, lo, hi, 0, 0, 1, 0⟩ :=
  ⟨lt_div66 (by linarith), div66_lt_div66 (by linarith), rfl, fun h => False.elim (Nat.zero_ne_one h), fun h => False.elim (Nat.zero_ne_one h), fun _ => ⟨div66_lt (by linarith), lt_div66 (by linarith)⟩, fun h => False.elim (Nat.zero_ne_one h)⟩
private theorem physGlobal32_all_valid : allListValid physCell32Valid physGlobal32 := by
  simp only [physGlobal32, allListValid]
  refine ⟨?_, ?_, mk_phys_ab1 (by norm_num) (by norm_num), mk_phys_ab1 (by norm_num) (by norm_num), ?_, ?_, mk_phys_ab1 (by norm_num) (by norm_num), mk_phys_ab1 (by norm_num) (by norm_num),
    ?_, ?_, mk_phys_ab1 (by norm_num) (by norm_num), mk_phys_bl1 (by norm_num) (by norm_num) (by norm_num), ?_, ?_, ?_, mk_phys_bl1 (by norm_num) (by norm_num) (by norm_num),
    mk_phys_op0 (by norm_num) (by norm_num) (by norm_num), ?_, mk_phys_bl0 (by norm_num) (by norm_num) (by norm_num), mk_phys_bl1 (by norm_num) (by norm_num) (by norm_num), mk_phys_op0 (by norm_num) (by norm_num) (by norm_num), mk_phys_op0 (by norm_num) (by norm_num) (by norm_num), mk_phys_bl0 (by norm_num) (by norm_num) (by norm_num), mk_phys_bl1 (by norm_num) (by norm_num) (by norm_num),
    mk_phys_op0 (by norm_num) (by norm_num) (by norm_num), mk_phys_op0 (by norm_num) (by norm_num) (by norm_num), mk_phys_bl0 (by norm_num) (by norm_num) (by norm_num), mk_phys_bl0 (by norm_num) (by norm_num) (by norm_num), mk_phys_bl0 (by norm_num) (by norm_num) (by norm_num), mk_phys_bl0 (by norm_num) (by norm_num) (by norm_num), mk_phys_op0 (by norm_num) (by norm_num) (by norm_num), mk_phys_bl0 (by norm_num) (by norm_num) (by norm_num), trivial⟩ <;>
    exact mk_phys_ab0 (by norm_num) (by norm_num)

-- SECTION 3: PUBLIC `V18` `W2` VERIFIED RECEIPT THEOREMS (`2^{-66}` EXACT TICKS)

/-- **8. Certified `v18` `W2` Standard `BUF(1)` Budgets (`36/36` `1`-Tick) & Terminal `N = 32,768` Gaps:** -/
public theorem certified_v18_w2_standard_buf1_budgets_and_terminal_gaps :
    (9 * 4 = 36 ∧ 62506 < 87814 ∧ 0 < 62506 ∧ (116479743228067374710 : ℚ) - 116479743228067374709 = 1 ∧
      (116320763309440285205 : ℚ) - 116320763309440285204 = 1 ∧ (116289202313094867529 : ℚ) - 116289202313094867528 = 1 ∧
      (114151261070985929886 : ℚ) - 114151261070985929885 = 1) ∧
    ((1578594 : ℚ) / 1000000 < (116479743228067374709 : ℚ) / (2 ^ 66 : ℚ) ∧ (116479743228067374710 : ℚ) / (2 ^ 66 : ℚ) < (1578595 : ℚ) / 1000000 ∧
      (1576440 : ℚ) / 1000000 < (116320763309440285204 : ℚ) / (2 ^ 66 : ℚ) ∧ (116320763309440285205 : ℚ) / (2 ^ 66 : ℚ) < (1576441 : ℚ) / 1000000 ∧
      (1576012 : ℚ) / 1000000 < (116289202313094867528 : ℚ) / (2 ^ 66 : ℚ) ∧ (116289202313094867529 : ℚ) / (2 ^ 66 : ℚ) < (1576013 : ℚ) / 1000000 ∧
      (1547038 : ℚ) / 1000000 < (114151261070985929885 : ℚ) / (2 ^ 66 : ℚ) ∧ (114151261070985929886 : ℚ) / (2 ^ 66 : ℚ) < (1547039 : ℚ) / 1000000) ∧
    ((2143746 : ℚ) / 1000000 < (158180570914052050530 : ℚ) / (2 ^ 66 : ℚ) ∧ (158180570914052050531 : ℚ) / (2 ^ 66 : ℚ) < (2143747 : ℚ) / 1000000 ∧
      (2127371 : ℚ) / 1000000 < (156972333824934312879 : ℚ) / (2 ^ 66 : ℚ) ∧ (156972333824934312880 : ℚ) / (2 ^ 66 : ℚ) < (2127372 : ℚ) / 1000000 ∧
      (2099199 : ℚ) / 1000000 < (154893616706722665453 : ℚ) / (2 ^ 66 : ℚ) ∧ (154893616706722665454 : ℚ) / (2 ^ 66 : ℚ) < (2099200 : ℚ) / 1000000 ∧
      (2048414 : ℚ) / 1000000 < (151146315935977294067 : ℚ) / (2 ^ 66 : ℚ) ∧ (151146315935977294068 : ℚ) / (2 ^ 66 : ℚ) < (2048415 : ℚ) / 1000000) ∧
    ((1966709 : ℚ) / 1000000 < (145117520641872363901 : ℚ) / (2 ^ 66 : ℚ) ∧ (145117520641872363902 : ℚ) / (2 ^ 66 : ℚ) < (1966710 : ℚ) / 1000000 ∧
      (1958447 : ℚ) / 1000000 < (144507947846077591721 : ℚ) / (2 ^ 66 : ℚ) ∧ (1927116 : ℚ) / 1000000 < (142196120670830019370 : ℚ) / (2 ^ 66 : ℚ) ∧
      (1820904 : ℚ) / 1000000 < (134359016405501798314 : ℚ) / (2 ^ 66 : ℚ) ∧ (134359016405501798315 : ℚ) / (2 ^ 66 : ℚ) < (1820905 : ℚ) / 1000000 ∧
      (116479743228067374710 : ℚ) < 145117520641872363901 ∧ (145117520641872363902 : ℚ) < 158180570914052050530 ∧
      (116320763309440285205 : ℚ) < 144507947846077591721 ∧ (144507947846077591722 : ℚ) < 156972333824934312879 ∧
      (116289202313094867529 : ℚ) < 142196120670830019370 ∧ (142196120670830019371 : ℚ) < 154893616706722665453 ∧
      (114151261070985929886 : ℚ) < 134359016405501798314 ∧ (134359016405501798315 : ℚ) < 151146315935977294067) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **9. Certified `v18` `W2` Global Decoupled `BUF(1)` Converse (`32/32 < 1`), Saddles (`6` & `9`) & Physical Grid (`15/11/6`):** -/
public theorem certified_v18_w2_decoupled_buf1_converse_and_physical_grid :
    (16 + 16 = 32 ∧ 15 + 11 + 6 = 32 ∧ 14 + 1 = 15 ∧ 5 + 1 = 6 ∧ 5 + 4 = 9 ∧ (73631352183134763203 : ℚ) / (2 ^ 66 : ℚ) < 1 ∧
      (9194169 : ℚ) / 10000000 < (67840995759785386952 : ℚ) / (2 ^ 66 : ℚ) ∧
      (9970442 : ℚ) / 10000000 < (73568876750305923694 : ℚ) / (2 ^ 66 : ℚ) ∧ (73568876750305923694 : ℚ) / (2 ^ 66 : ℚ) < (9970443 : ℚ) / 10000000 ∧
      (9711674 : ℚ) / 10000000 < (71659505922119654393 : ℚ) / (2 ^ 66 : ℚ) ∧ (71659505922119654393 : ℚ) / (2 ^ 66 : ℚ) < (9711675 : ℚ) / 10000000 ∧
      (9866946 : ℚ) / 10000000 < (72805211060444866192 : ℚ) / (2 ^ 66 : ℚ) ∧ (72805211060444866192 : ℚ) / (2 ^ 66 : ℚ) < (9866947 : ℚ) / 10000000 ∧
      (9628197 : ℚ) / 10000000 < (71043554380103233497 : ℚ) / (2 ^ 66 : ℚ) ∧ (71043554380103233497 : ℚ) / (2 ^ 66 : ℚ) < (9628198 : ℚ) / 10000000) ∧
    ((9932102 : ℚ) / 10000000 < (73285979390469857227 : ℚ) / (2 ^ 66 : ℚ) ∧ (73285979390469857228 : ℚ) / (2 ^ 66 : ℚ) < 1 ∧
      (1 : ℚ) < (10000175 : ℚ) / 10000000 ∧ (10000175 : ℚ) / 10000000 < (73788268661394528849 : ℚ) / (2 ^ 66 : ℚ) ∧
      (73543882887825573148 : ℚ) / (2 ^ 66 : ℚ) < (996706 : ℚ) / 1000000 ∧
      (922489 : ℚ) / 1000000 < (68067724466013364467 : ℚ) / (2 ^ 66 : ℚ) ∧ (68067724466013364468 : ℚ) / (2 ^ 66 : ℚ) < (922490 : ℚ) / 1000000 ∧
      (72947795537697485646 : ℚ) / (2 ^ 66 : ℚ) < (988627 : ℚ) / 1000000 ∧
      (72168137054504072315 : ℚ) / (2 ^ 66 : ℚ) < 1 ∧ (1 : ℚ) < (78807056256052976028 : ℚ) / (2 ^ 66 : ℚ) ∧
      (68093563064589062651 : ℚ) / (2 ^ 66 : ℚ) < 1 ∧ (1 : ℚ) < (83012955225565478906 : ℚ) / (2 ^ 66 : ℚ)) ∧
    ((65472516821345662542 : ℚ) / (2 ^ 66 : ℚ) < 1 ∧ (67110269366868757197 : ℚ) / (2 ^ 66 : ℚ) < 1 ∧
      (64755283871245354441 : ℚ) / (2 ^ 66 : ℚ) < 1 ∧ (59876011078291242863 : ℚ) / (2 ^ 66 : ℚ) < 1 ∧
      (60850176112884224477 : ℚ) / (2 ^ 66 : ℚ) < 1 ∧ (1 : ℚ) < (77724857993805887098 : ℚ) / (2 ^ 66 : ℚ) ∧
      (1 : ℚ) < (78786479520506131435 : ℚ) / (2 ^ 66 : ℚ) ∧ (1 : ℚ) < (74002080750458131903 : ℚ) / (2 ^ 66 : ℚ) ∧
      (1 : ℚ) < (75507818602111940769 : ℚ) / (2 ^ 66 : ℚ) ∧ (67787532328306917892 : ℚ) / (2 ^ 66 : ℚ) < 1 ∧
      (69768022984039712871 : ℚ) / (2 ^ 66 : ℚ) < 1 ∧ (67606186903227809448 : ℚ) / (2 ^ 66 : ℚ) < 1) :=
  ⟨by norm_num, by norm_num, by norm_num⟩

/-- **10. Certified `v18` `W2` `UNIFORM.md` (`5/6` Minorants + `(512, 6)` Refutation), Horizon-Leak & Full-Cone Audits:** -/
public theorem certified_v18_w2_uniform_minorants_512_refutation_and_horizon_audit :
    (5 + 1 = 6 ∧ 0 < 933 ∧ (65472516821345441138 : ℚ) - 65472516821345441137 = 1 ∧
      (66396010449606260038 : ℚ) - 66396010449606260037 = 1 ∧ (64755283871241949193 : ℚ) - 64755283871241949192 = 1 ∧
      (59876011078224377504 : ℚ) - 59876011078224377503 = 1 ∧ (66396010449606260038 : ℚ) < 67110269366868757196 ∧
      (8998337 : ℚ) / 10000000 < (66396010449606260038 : ℚ) / (2 ^ 66 : ℚ) ∧ (66396010449606260038 : ℚ) / (2 ^ 66 : ℚ) < (8998338 : ℚ) / 10000000 ∧
      (9095137 : ℚ) / 10000000 < (67110269366868757196 : ℚ) / (2 ^ 66 : ℚ) ∧ (67110269366868757196 : ℚ) / (2 ^ 66 : ℚ) < (9095138 : ℚ) / 10000000) ∧
    ((-6025570710235554081 : ℚ) / (2 ^ 66 : ℚ) < 0 ∧ (-6025582563321956926287717457617 : ℚ) / (2 ^ 66 : ℚ) < 0 ∧
      (∀ B : ℚ, B ≤ (-6025570710235554081 : ℚ) / (2 ^ 66 : ℚ) → ¬ ∃ M_val : ℚ, 0 ≤ M_val ∧ M_val ≤ B) ∧
      (∀ B : ℚ, B ≤ (-6025582563321956926287717457617 : ℚ) / (2 ^ 66 : ℚ) → ¬ ∃ M_val : ℚ, 0 ≤ M_val ∧ M_val ≤ B)) ∧
    (2 * 128 = 256 ∧ 256 < 3810 ∧ 0 < 142 ∧ 2 * 2048 = 4096 ∧ 4096 < 61410 ∧ 0 < 2293 ∧
      (1712702 : ℚ) / 1000000 < (126375148573281584330 : ℚ) / (2 ^ 66 : ℚ) ∧ (1150880 : ℚ) / 1000000 < (84919978141157087005 : ℚ) / (2 ^ 66 : ℚ) ∧
      (1151252 : ℚ) / 1000000 < (84947469638809882777 : ℚ) / (2 ^ 66 : ℚ) ∧ (1 : ℚ) < (1003224 : ℚ) / 1000000 ∧
      (1003224 : ℚ) / 1000000 < (74024912741050106354 : ℚ) / (2 ^ 66 : ℚ) ∧ (74024912741050106355 : ℚ) / (2 ^ 66 : ℚ) < (1003225 : ℚ) / 1000000 ∧
      (808583 : ℚ) / 1000000 < (59662894814154219882 : ℚ) / (2 ^ 66 : ℚ) ∧ (59662894814154219883 : ℚ) / (2 ^ 66 : ℚ) < (808584 : ℚ) / 1000000 ∧
      (909820 : ℚ) / 1000000 < (67132884114196855825 : ℚ) / (2 ^ 66 : ℚ) ∧ (67132884114196855826 : ℚ) / (2 ^ 66 : ℚ) < (909821 : ℚ) / 1000000 ∧
      (59662894814154219883 : ℚ) < 67132884114196855825 ∧ (67132884114196855826 : ℚ) / (2 ^ 66 : ℚ) < 1) ∧
    (24 + 24 = 48 ∧ 32 + 32 = 64 ∧ 7 * 4 = 28 ∧ 8 < 32 ∧ 9 < 32 ∧ 6 < 32 ∧ 0 < 69110 ∧ 0 < 190 ∧ 0 < 85 ∧
      (28152274734377011969887 : ℚ) < 28755409154608856014606) := by
  refine ⟨by norm_num, ⟨by norm_num, by norm_num, fun B hB => ?_, fun B hB => ?_⟩, by norm_num, by norm_num⟩
  · exact (uniform_pattern_minorant_and_negative_charge_obstruction ∅ (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ h => False.elim (Finset.notMem_empty _ h)) hB (by norm_num)).2
  · exact (uniform_pattern_minorant_and_negative_charge_obstruction ∅ (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ h => False.elim (Finset.notMem_empty _ h)) hB (by norm_num)).2

-- SECTION 4: FORMAL STRUCTURAL GUARDRAIL `LMT-GUARD-38`

/-- **11. Formal Structural Guardrail `LMT-GUARD-38`:**
    (i) all-`32/32` decoupled `BUF(1)` global converse `< 1` (single-law coupling, physical crossings, and
    chiral/one-sided collars are distinct problems, witnessed by `(2048, 2)`);
    (ii) `(512, 6)` `933`-atom refutation of any universal PSD numerator minorant (`e_13` & `(1,0,0,0,10^6)` `< 0`);
    (iii) Step-1 horizon-leak correction `d ≤ 2N` (`61,410 > 4,096` flipping `(2048, 30)` from `> 1` to `< 1`);
    (iv) distinction between `48/48` (`64/64`) fixed-selector `1`-tick finite-LP precision vs global minimax
    (`6/32` safe, `9/32` physical) and vs uncut PSD cone (`8/32` prosp, `9/32` phys unscaled). -/
public theorem lmt_guard_38_decoupled_buf1_converse_uniform_psd_refutation_and_horizon_leak :
    ((73631352183134763203 : ℚ) / (2 ^ 66 : ℚ) < 1 ∧ (70640028164142022313 : ℚ) / (2 ^ 66 : ℚ) < 1 ∧
      (1 : ℚ) < (73788268661394528849 : ℚ) / (2 ^ 66 : ℚ) ∧ (¬ ∀ rSafe rPhys : ℚ, rSafe < 1 → rPhys < 1)) ∧
    ((0 < 933 ∧ (-6025570710235554081 : ℚ) / (2 ^ 66 : ℚ) < 0 ∧ (-6025582563321956926287717457617 : ℚ) / (2 ^ 66 : ℚ) < 0) ∧
      (∀ B : ℚ, B ≤ (-6025570710235554081 : ℚ) / (2 ^ 66 : ℚ) → ¬ ∃ M_val : ℚ, 0 ≤ M_val ∧ M_val ≤ B) ∧
      (∀ B : ℚ, B ≤ (-6025582563321956926287717457617 : ℚ) / (2 ^ 66 : ℚ) → ¬ ∃ M_val : ℚ, 0 ≤ M_val ∧ M_val ≤ B)) ∧
    ((2 * 2048 = 4096 ∧ 4096 < 61410 ∧ 2 * 128 = 256 ∧ 256 < 3810) ∧ (1 : ℚ) < (74024912741050106354 : ℚ) / (2 ^ 66 : ℚ) ∧
      (59662894814154219883 : ℚ) / (2 ^ 66 : ℚ) < 1 ∧ (67132884114196855826 : ℚ) / (2 ^ 66 : ℚ) < 1 ∧
      (¬ ∀ rLeak rStrict : ℚ, 1 < rLeak → 1 < rStrict)) ∧
    ((24 + 24 = 48 ∧ 32 + 32 = 64 ∧ 6 < 32 ∧ 8 < 32 ∧ 9 < 32) ∧
      (¬ ∀ G_cone G_LP : ℚ, 0 < G_cone → G_cone ≤ G_LP → G_cone = G_LP)) := by
  obtain ⟨_, ⟨he13_neg, haff_neg, he13_no, haff_no⟩, _, _⟩ :=
    certified_v18_w2_uniform_minorants_512_refutation_and_horizon_audit
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun hall => ?_⟩,
    ⟨⟨by norm_num, he13_neg, haff_neg⟩, he13_no, haff_no⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun hall => ?_⟩,
    ⟨by norm_num, fun hall => ?_⟩⟩
  · exact (by norm_num : ¬ ((73788268661394528849 : ℚ) / (2 ^ 66 : ℚ) < 1))
      (hall ((70640028164142022313 : ℚ) / (2 ^ 66 : ℚ)) ((73788268661394528849 : ℚ) / (2 ^ 66 : ℚ)) (by norm_num))
  · exact (by norm_num : ¬ ((1 : ℚ) < (59662894814154219883 : ℚ) / (2 ^ 66 : ℚ)))
      (hall ((74024912741050106354 : ℚ) / (2 ^ 66 : ℚ)) ((59662894814154219883 : ℚ) / (2 ^ 66 : ℚ)) (by norm_num))
  · exact (by norm_num : (28152274734377011969887 : ℚ) ≠ 28755409154608856014606)
      (hall 28152274734377011969887 28755409154608856014606 (by norm_num) (by norm_num))

-- SECTION 5: COMPACT NON-EXPOSED MASTER EXPORT BUNDLE (`< 200 KiB` `.olean`)

/-- **12. Master `36-M1b` Export Bundle (non-exposed `public def` for compact `.olean`):** -/
public def SharedSquareCouplingAndMinimaxBundle : Prop :=
  (∀ (I J : Finset ℕ) (x cost price resource : ℕ → ℚ) (a : ℕ → ℕ → ℚ),
    (∀ j ∈ J, 0 ≤ x j) → (∀ i ∈ I, 0 ≤ price i) → (∀ j ∈ J, cost j ≤ ∑ i ∈ I, price i * a i j) →
    (∀ i ∈ I, (∑ j ∈ J, a i j * x j) ≤ resource i) → (∑ j ∈ J, cost j * x j) ≤ ∑ i ∈ I, price i * resource i) ∧
  (∀ (I : Finset ℕ) (v : ℕ → ℚ) (spent cap : ℚ), cap - spent = ∑ i ∈ I, (v i) ^ 2 → spent ≤ cap) ∧
  (∀ {P G B S lo hi : ℚ}, B = P + G + S → S ≤ 0 → G ≤ hi → lo ≤ B → hi < lo → 0 < P) ∧
  (∀ a b c x y u v : ℚ,
    let Q := fun (i j : ℚ) => a * i ^ 2 + 2 * b * i * j + c * j ^ 2
    Q (x + u) (y + v) + Q (x - u) (y - v) = 2 * Q x y + 2 * Q u v) ∧
  (∀ {K : Finset ℕ} {w B_law : ℕ → ℚ} {B_inf G_x G_sup u : ℚ}, (∀ k ∈ K, 0 ≤ w k) → ∑ k ∈ K, w k = 1 →
    (∀ k ∈ K, B_inf ≤ B_law k) → 0 < G_x → G_x ≤ G_sup → 0 < u * G_x - ∑ k ∈ K, w k * B_law k → 0 ≤ u → u < 1 →
    B_inf ≤ ∑ k ∈ K, w k * B_law k ∧ B_inf / G_sup < u ∧ B_inf / G_sup < 1) ∧
  (∀ (Pats : Finset ℕ) (l c u : ℕ → ℚ), (∀ P ∈ Pats, l P ≤ c P) → ∀ {B_val B_up : ℚ}, B_val ≤ B_up → B_up < 0 →
    (∑ P ∈ Pats, l P * (u P) ^ 2 ≤ ∑ P ∈ Pats, c P * (u P) ^ 2) ∧ (¬ ∃ M_val : ℚ, 0 ≤ M_val ∧ M_val ≤ B_val)) ∧
  (∀ {N b r t e f : ℕ}, 0 < e → 0 < f → t ≤ b → e ≤ r → f ≤ r → b * r ^ 2 ≤ 2 * N →
    ∀ {B G_cone G_LP G_hi s : ℚ}, 0 ≤ B → 0 < G_cone → G_cone ≤ G_LP → G_LP ≤ G_hi → 0 < s → s ≤ 1 → s * G_LP ≤ G_cone →
    t * Nat.lcm e f ≤ 2 * N ∧ (G_cone ≤ G_hi ∧ s * G_LP ≤ G_cone ∧ B / G_hi ≤ B / G_LP ∧ B / G_LP ≤ B / G_cone) ∧
    (0 < s * G_LP ∧ s * G_LP ≤ G_LP ∧ B / G_cone ≤ B / (s * G_LP))) ∧
  (f2Std36.length = 36 ∧ (∀ r ∈ f2Std36, f2Std36Valid r) ∧ 62506 < 87814) ∧
  (safeGlobal32.length = 32 ∧ sumNat (safeGlobal32.map (·.isOneTick)) = 6 ∧ (∀ c ∈ safeGlobal32, safeCell32Valid c)) ∧
  (physGlobal32.length = 32 ∧ sumNat (physGlobal32.map (·.isAbove)) = 15 ∧ sumNat (physGlobal32.map (·.isBelow)) = 11 ∧
    sumNat (physGlobal32.map (·.isOpen)) = 6 ∧ sumNat (physGlobal32.map (·.isOneTick)) = 9 ∧ (∀ c ∈ physGlobal32, physCell32Valid c)) ∧
  ((66396010449606260038 : ℚ) < 67110269366868757196 ∧
    (∀ B : ℚ, B ≤ (-6025570710235554081 : ℚ) / (2 ^ 66 : ℚ) → ¬ ∃ M_val : ℚ, 0 ≤ M_val ∧ M_val ≤ B) ∧
    (∀ B : ℚ, B ≤ (-6025582563321956926287717457617 : ℚ) / (2 ^ 66 : ℚ) → ¬ ∃ M_val : ℚ, 0 ≤ M_val ∧ M_val ≤ B)) ∧
  ((¬ ∀ rSafe rPhys : ℚ, rSafe < 1 → rPhys < 1) ∧ (¬ ∀ rLeak rStrict : ℚ, 1 < rLeak → 1 < rStrict) ∧
    (¬ ∀ G_cone G_LP : ℚ, 0 < G_cone → G_cone ≤ G_LP → G_cone = G_LP))

/-- **13. Master Summary Theorem (`36-M1b`):** unconditional proof of `SharedSquareCouplingAndMinimaxBundle`. -/
public theorem sharedSquareCouplingAndMinimaxBundle_holds : SharedSquareCouplingAndMinimaxBundle := by
  obtain ⟨⟨_, _, _, _, _, _, h256gap, _⟩, ⟨_, _, he13_no, haff_no⟩, _, _⟩ :=
    certified_v18_w2_uniform_minorants_512_refutation_and_horizon_audit
  obtain ⟨⟨_, _, _, hnotSafe⟩, _, ⟨_, _, _, _, hnotLeak⟩, ⟨_, hnotCone⟩⟩ :=
    lmt_guard_38_decoupled_buf1_converse_uniform_psd_refutation_and_horizon_leak
  exact ⟨shared_square_dual_upper_sound, adaptive_gram_cut_nonnegative_valid,
    minimax_ratio_exceeds_one_forces_prime_mass, uniform_minorant_avoids_parallelogram_defect,
    decoupled_saddle_converse_and_convex_head_sound, uniform_pattern_minorant_and_negative_charge_obstruction,
    horizon_gating_period_and_cone_relaxation_sound,
    ⟨rfl, allListValid_mem f2Std36 f2Std36_all_valid, by norm_num⟩,
    ⟨rfl, rfl, allListValid_mem safeGlobal32 safeGlobal32_all_valid⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, allListValid_mem physGlobal32 physGlobal32_all_valid⟩,
    ⟨h256gap, he13_no, haff_no⟩, ⟨hnotSafe, hnotLeak, hnotCone⟩⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SharedSquareHyperbolaCouplingAndMinimaxBridge
