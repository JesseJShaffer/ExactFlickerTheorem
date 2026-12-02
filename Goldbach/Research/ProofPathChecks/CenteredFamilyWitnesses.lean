import Goldbach.Research.ProofPathChecks.ProgressionTargetMoments
import Mathlib.Tactic.Primality

/-! Consecutive witnesses in the two centered prime windows of the rail-8 family.
Each offset is measured in odd slots from the first borrowed lower address. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.CenteredFamilyWitnesses

open Goldbach.Research.ProofPathChecks.PrimorialBisection (familyTarget)
open Goldbach.Research.ProofPathChecks.ProgressionTargetMoments
  (centeredWidth centeredMargin centered_margin_iff_window_pair mem_primeWindow goldbach_of_centered_margin)
open limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)

def witnessWidth (t : ℕ) : ℕ := if t≤2 then 30030 else 510510

private def nthOr {α : Type} (d : α) : List α → ℕ → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthOr d xs n

private def offsetChunks : List (List ℕ) := [
  [50, 20, 350, 20, 50, 113, 23, 194, 89, 83, 14, 35, 29, 218, 98, 50],
  [245, 29, 23, 125, 29, 23, 89, 50, 134, 98, 14, 14, 14, 14, 218, 23],
  [350, 14, 593, 83, 113, 14, 134, 215, 20, 14, 278, 173, 554, 20, 89, 50],
  [350, 224, 485, 98, 29, 230, 89, 50, 20, 14, 20, 239, 23, 50, 98, 20],
  [89, 239, 29, 245, 350, 14, 35, 329, 464, 20, 23, 98, 173, 23, 29, 50],
  [125, 20, 83, 98, 224, 89, 35, 14, 194, 113, 443, 20, 215, 98, 194, 23],
  [35, 20, 329, 233, 218, 230, 98, 14, 230, 548, 89, 359, 134, 98, 128, 98],
  [20, 413, 239, 23, 113, 350, 50, 125, 29, 23, 98, 23, 83, 134, 230, 35]]

private def offsetAt (i : ℕ) : ℕ :=
  nthOr 0 (nthOr [] offsetChunks (i / 16)) (i % 16)

private def lowerAddress (t : ℕ) : ℕ :=
  let E := familyTarget t
  let X := centeredWidth (witnessWidth t) E
  X+(E-10*X)+1+2*offsetAt (t-1)

private def checkAt (i : ℕ) : Bool :=
  let t := i+1
  let E := familyTarget t
  let W := witnessWidth t
  let X := centeredWidth W E
  let a := lowerAddress t
  let g := E-a
  Nat.blt 0 W && Nat.ble (200*W) E && Nat.ble X a && Nat.blt a (2*X) &&
    Nat.ble (8*X) g && Nat.blt g (9*X) && Nat.beq (a+g) E

private def checkTree : ℕ → ℕ → Bool
  | 0, s => checkAt s
  | d + 1, s => checkTree d s && checkTree d (s + 2 ^ d)

private theorem checkTree_sound :
    ∀ d s i : ℕ, checkTree d s = true → s ≤ i → i < s + 2 ^ d → checkAt i = true
  | 0, s, i, h, hlo, hhi => by
    have : i = s := le_antisymm (Nat.lt_succ_iff.mp hhi) hlo
    rwa [this]
  | d + 1, s, i, h, hlo, hhi => by
    simp only [checkTree, Bool.and_eq_true] at h
    rcases lt_or_ge i (s + 2 ^ d) with hlt | hge
    · exact checkTree_sound d s i h.1 hlo hlt
    · exact checkTree_sound d (s + 2 ^ d) i h.2 hge (by rw [pow_succ] at hhi; linarith)

private theorem check_0 : checkTree 4 0 = true := rfl
private theorem check_1 : checkTree 4 16 = true := rfl
private theorem check_2 : checkTree 4 32 = true := rfl
private theorem check_3 : checkTree 4 48 = true := rfl
private theorem check_4 : checkTree 4 64 = true := rfl
private theorem check_5 : checkTree 4 80 = true := rfl
private theorem check_6 : checkTree 4 96 = true := rfl
private theorem check_7 : checkTree 4 112 = true := rfl

private theorem checkAt_all {i : ℕ} (hi : i < 128) : checkAt i = true := by
  rcases lt_or_ge i 16 with h1 | h1
  · exact checkTree_sound 4 0 i check_0 (Nat.zero_le i) h1
  · rcases lt_or_ge i 32 with h2 | h2
    · exact checkTree_sound 4 16 i check_1 h1 h2
    · rcases lt_or_ge i 48 with h3 | h3
      · exact checkTree_sound 4 32 i check_2 h2 h3
      · rcases lt_or_ge i 64 with h4 | h4
        · exact checkTree_sound 4 48 i check_3 h3 h4
        · rcases lt_or_ge i 80 with h5 | h5
          · exact checkTree_sound 4 64 i check_4 h4 h5
          · rcases lt_or_ge i 96 with h6 | h6
            · exact checkTree_sound 4 80 i check_5 h5 h6
            · rcases lt_or_ge i 112 with h7 | h7
              · exact checkTree_sound 4 96 i check_6 h6 h7
              · exact checkTree_sound 4 112 i check_7 h7 (by linarith)

private def chunkPairs0 : List (ℕ × ℕ) := [(4001383, 33783649), (7725043, 67837729), (12260233, 101080279), (17875183, 133243069), (18896263, 169999729), (24511999, 202161733), (30127429, 234324043), (31148791, 271080421), (36764191, 303242761), (37785199, 339999493), (43400671, 372161761), (49016323, 404323849), (50037331, 441080581), (55653319, 473242333), (56674099, 509999293), (62289613, 542161519)]
private theorem chunkEq0 : (List.range 16).map (fun m => (lowerAddress (0 + m + 1), familyTarget (0 + m + 1) - lowerAddress (0 + m + 1))) = chunkPairs0 := rfl
private theorem chunkMem0 : ∀ p ∈ chunkPairs0, p.1.Prime ∧ p.2.Prime := by
  intro p hp
  simp only [chunkPairs0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals
    primality (cert := .witnesses [
      .lucas {root := 5, primeFactors := [2, 3, 13, 37]}, .lucas {root := 6, primeFactors := [2, 3, 7, 11, 2887]}, .lucas {root := 15, primeFactors := [2, 3, 11, 31, 43]},
      .lucas {root := 19, primeFactors := [2, 3, 351913]}, .lucas {root := 5, primeFactors := [2, 3, 7, 131]}, .lucas {root := 3, primeFactors := [2, 3, 13, 33013]},
      .lucas {root := 13, primeFactors := [2, 3, 7, 29, 59]}, .lucas {root := 6, primeFactors := [2, 5, 181]}, .lucas {root := 5, primeFactors := [2, 1811]},
      .lucas {root := 5, primeFactors := [2, 3, 47, 3623]}, .lucas {root := 13, primeFactors := [2, 3, 5, 11]}, .lucas {root := 3, primeFactors := [2, 3, 13, 109, 1321]},
      .lucas {root := 2, primeFactors := [2, 3, 7]}, .lucas {root := 3, primeFactors := [2, 3, 13, 101, 2269]}, .lucas {root := 6, primeFactors := [2, 3, 7, 37, 43, 997]},
      .lucas {root := 2, primeFactors := [2, 23, 127]}, .lucas {root := 5, primeFactors := [2, 3, 7, 11, 5843]}, .lucas {root := 2, primeFactors := [2, 3, 643]},
      .lucas {root := 19, primeFactors := [2, 3, 17, 208333]}, .lucas {root := 3, primeFactors := [2, 137]}, .lucas {root := 5, primeFactors := [2, 19, 1097]},
      .lucas {root := 6, primeFactors := [2, 7, 41687]}, .lucas {root := 3, primeFactors := [2, 3, 7, 583619]}, .lucas {root := 2, primeFactors := [2, 5, 23, 89, 823]},
      .lucas {root := 6, primeFactors := [2, 3, 16846811]}, .lucas {root := 3, primeFactors := [2, 179]}, .lucas {root := 3, primeFactors := [2, 73, 1433]},
      .lucas {root := 6, primeFactors := [2, 3, 836873]}, .lucas {root := 11, primeFactors := [2, 3, 13, 61]}, .lucas {root := 3, primeFactors := [2, 3, 19, 114193]},
      .lucas {root := 3, primeFactors := [2, 3, 39054007]}, .lucas {root := 5, primeFactors := [2, 89, 307]}, .lucas {root := 3, primeFactors := [2, 3, 5, 19, 54647]},
      .lucas {root := 3, primeFactors := [2, 5, 181]}, .lucas {root := 2, primeFactors := [2, 28961]}, .lucas {root := 3, primeFactors := [2, 3, 57923]},
      .lucas {root := 2, primeFactors := [2, 3, 5, 13, 347539]}, .lucas {root := 11, primeFactors := [2, 3, 23, 37]}, .lucas {root := 2, primeFactors := [2, 5, 40849]},
      .lucas {root := 6, primeFactors := [2, 3, 5, 408491]}, .lucas {root := 2, primeFactors := [2, 3, 5, 101, 139]}, .lucas {root := 11, primeFactors := [2, 3, 5, 842341]},
      .lucas {root := 3, primeFactors := [2, 3, 17, 31]}, .lucas {root := 3, primeFactors := [2, 3, 11, 181, 3163]}, .lucas {root := 3, primeFactors := [2, 3, 23, 139]},
      .lucas {root := 2, primeFactors := [2, 3, 7, 211, 19183]}, .lucas {root := 3, primeFactors := [2, 53, 853]}, .lucas {root := 3, primeFactors := [2, 3, 5, 1446689]},
      .lucas {root := 2, primeFactors := [2, 3, 23, 53]}, .lucas {root := 7, primeFactors := [2, 3, 5, 53, 14629]}, .lucas {root := 2, primeFactors := [2, 3, 5, 313]},
      .lucas {root := 2, primeFactors := [2, 3, 29, 93901]}, .lucas {root := 31, primeFactors := [2, 5, 101, 139]}, .lucas {root := 3, primeFactors := [2, 701951]},
      .lucas {root := 11, primeFactors := [2, 3, 5615609]}, .lucas {root := 3, primeFactors := [2, 3, 31, 61]}, .lucas {root := 7, primeFactors := [2, 3, 5, 7, 34039]},
      .lucas {root := 19, primeFactors := [2, 5, 31, 71, 167]}, .lucas {root := 5, primeFactors := [2, 3675671]}, .lucas {root := 2, primeFactors := [2, 3, 5, 7351343]},
      .lucas {root := 3, primeFactors := [2, 3, 7, 19, 41]}, .lucas {root := 3, primeFactors := [2, 181]}, .lucas {root := 2, primeFactors := [2, 41, 83]},
      .lucas {root := 5, primeFactors := [2, 3, 2897, 13613]}, .lucas {root := 11, primeFactors := [2, 3, 7]}, .lucas {root := 2, primeFactors := [2, 5, 1009]},
      .lucas {root := 5, primeFactors := [2, 10091]}, .lucas {root := 2, primeFactors := [2, 3, 20183]}, .lucas {root := 2, primeFactors := [2, 3, 13, 242197]},
      .lucas {root := 3, primeFactors := [2, 3, 11, 13, 79]}, .lucas {root := 6, primeFactors := [2, 3, 11, 19, 67783]}, .lucas {root := 5, primeFactors := [2, 3, 7, 11, 23, 977]},
      .lucas {root := 3, primeFactors := [2, 5, 37]}, .lucas {root := 3, primeFactors := [2, 3, 17, 37, 97, 1481]}])
private theorem chunkPrimes0 (j : ℕ) (hj : j < 16) :
    (lowerAddress (0 + j + 1)).Prime ∧ (familyTarget (0 + j + 1) - lowerAddress (0 + j + 1)).Prime := by
  have hm : (lowerAddress (0 + j + 1), familyTarget (0 + j + 1) - lowerAddress (0 + j + 1)) ∈ chunkPairs0 := by
    rw [← chunkEq0]
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  exact chunkMem0 _ hm

private def chunkPairs1 : List (ℕ × ℕ) := [(67905613, 574323259), (68926201, 611080411), (74541799, 643242553), (75563023, 679999069), (81178441, 712161391), (86794039, 744323533), (87815191, 781080121), (93430723, 813242329), (94451911, 849998881), (100067449, 882161083), (105682891, 914323381), (106703911, 951080101), (112319521, 983242231), (113340541, 1019998951), (118956559, 1052160673), (124571779, 1084323193)]
private theorem chunkEq1 : (List.range 16).map (fun m => (lowerAddress (16 + m + 1), familyTarget (16 + m + 1) - lowerAddress (16 + m + 1))) = chunkPairs1 := rfl
private theorem chunkMem1 : ∀ p ∈ chunkPairs1, p.1.Prime ∧ p.2.Prime := by
  intro p hp
  simp only [chunkPairs1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals
    primality (cert := .witnesses [
      .lucas {root := 5, primeFactors := [2, 3, 883]}, .lucas {root := 2, primeFactors := [2, 89, 10597]}, .lucas {root := 2, primeFactors := [2, 3, 1886267]},
      .lucas {root := 2, primeFactors := [2, 13, 17, 19, 41]}, .lucas {root := 2, primeFactors := [2, 3, 139, 688637]}, .lucas {root := 3, primeFactors := [2, 3, 5, 547]},
      .lucas {root := 39, primeFactors := [2, 3, 5, 7, 16411]}, .lucas {root := 3, primeFactors := [2, 3, 5, 67, 563]}, .lucas {root := 2, primeFactors := [2, 3, 3394891]},
      .lucas {root := 2, primeFactors := [2, 3, 5, 20369347]}, .lucas {root := 2, primeFactors := [2, 11, 29]}, .lucas {root := 2, primeFactors := [2, 5, 59, 7019]},
      .lucas {root := 6, primeFactors := [2, 3, 4141211]}, .lucas {root := 5, primeFactors := [2, 7, 113]}, .lucas {root := 2, primeFactors := [2, 3, 47]},
      .lucas {root := 2, primeFactors := [2, 5, 1693]}, .lucas {root := 10, primeFactors := [2, 3, 1583, 16931]}, .lucas {root := 3, primeFactors := [2, 3, 7, 439]},
      .lucas {root := 6, primeFactors := [2, 3, 683, 18439]}, .lucas {root := 6, primeFactors := [2, 3, 7, 397, 971]}, .lucas {root := 23, primeFactors := [2, 3, 5, 7, 241, 401]},
      .lucas {root := 6, primeFactors := [2, 3, 5, 41, 47, 97, 127]}, .lucas {root := 3, primeFactors := [2, 3, 283]}, .lucas {root := 2, primeFactors := [2, 11, 1699]},
      .lucas {root := 15, primeFactors := [2, 3, 43, 37379]}, .lucas {root := 2, primeFactors := [2, 3, 23, 53]}, .lucas {root := 3, primeFactors := [2, 5, 53, 14629]},
      .lucas {root := 2, primeFactors := [2, 3, 62026961]}, .lucas {root := 3, primeFactors := [2, 11, 31, 37]}, .lucas {root := 6, primeFactors := [2, 3, 5, 29, 100937]},
      .lucas {root := 11, primeFactors := [2, 3, 13, 61]}, .lucas {root := 7, primeFactors := [2, 3, 5, 19, 114193]}, .lucas {root := 7, primeFactors := [2, 3, 5, 7, 107]},
      .lucas {root := 11, primeFactors := [2, 3, 7, 11, 202231]}, .lucas {root := 12, primeFactors := [2, 3, 5, 11, 151]}, .lucas {root := 3, primeFactors := [2, 5, 49831]},
      .lucas {root := 29, primeFactors := [2, 3, 17, 1993241]}, .lucas {root := 6, primeFactors := [2, 3, 5, 7, 67, 137]}, .lucas {root := 11, primeFactors := [2, 11, 109]},
      .lucas {root := 7, primeFactors := [2, 2399]}, .lucas {root := 11, primeFactors := [2, 3, 5, 41, 4799]}, .lucas {root := 3, primeFactors := [2, 13, 23]},
      .lucas {root := 2, primeFactors := [2, 2393]}, .lucas {root := 21, primeFactors := [2, 3, 13, 67, 4787]}, .lucas {root := 7, primeFactors := [2, 719]},
      .lucas {root := 5, primeFactors := [2, 3, 1439]}, .lucas {root := 2, primeFactors := [2, 25903]}, .lucas {root := 5, primeFactors := [2, 3, 11, 43, 103613]},
      .lucas {root := 6, primeFactors := [2, 3, 47, 347]}, .lucas {root := 3, primeFactors := [2, 3, 195709]}, .lucas {root := 3, primeFactors := [2, 3, 5, 3522763]},
      .lucas {root := 3, primeFactors := [2, 7, 11, 31]}, .lucas {root := 2, primeFactors := [2, 3, 19, 133673]}, .lucas {root := 6, primeFactors := [2, 3, 5, 15238723]},
      .lucas {root := 5, primeFactors := [2, 37, 83]}, .lucas {root := 3, primeFactors := [2, 3, 5, 193, 6143]}, .lucas {root := 3, primeFactors := [2, 3, 7, 47, 73]},
      .lucas {root := 2, primeFactors := [2, 11, 144103]}, .lucas {root := 10, primeFactors := [2, 3, 5, 3170267]}, .lucas {root := 2, primeFactors := [2, 277]},
      .lucas {root := 11, primeFactors := [2, 3, 5, 211, 1109]}, .lucas {root := 3, primeFactors := [2, 3, 5, 89]}, .lucas {root := 11, primeFactors := [2, 3, 5, 491, 66751]},
      .lucas {root := 2, primeFactors := [2, 3, 149]}, .lucas {root := 2, primeFactors := [2, 2683]}, .lucas {root := 3, primeFactors := [2, 11, 10733]},
      .lucas {root := 6, primeFactors := [2, 3, 5, 1889009]}, .lucas {root := 10, primeFactors := [2, 3, 421, 673]}, .lucas {root := 3, primeFactors := [2, 3, 5, 6799993]},
      .lucas {root := 6, primeFactors := [2, 3, 7, 37]}, .lucas {root := 3, primeFactors := [2, 3, 7, 911, 3109]}, .lucas {root := 2, primeFactors := [2, 3, 5, 11, 19]},
      .lucas {root := 5, primeFactors := [2, 23, 238261]}, .lucas {root := 10, primeFactors := [2, 3, 10960007]}, .lucas {root := 3, primeFactors := [2, 3, 13, 23, 71, 163]},
      .lucas {root := 13, primeFactors := [2, 3, 20761963]}, .lucas {root := 2, primeFactors := [2, 3, 5, 251]}, .lucas {root := 6, primeFactors := [2, 5, 376501]},
      .lucas {root := 5, primeFactors := [2, 3, 3765011]}, .lucas {root := 5, primeFactors := [2, 3, 45180133]}])
private theorem chunkPrimes1 (j : ℕ) (hj : j < 16) :
    (lowerAddress (16 + j + 1)).Prime ∧ (familyTarget (16 + j + 1) - lowerAddress (16 + j + 1)).Prime := by
  have hm : (lowerAddress (16 + j + 1), familyTarget (16 + j + 1) - lowerAddress (16 + j + 1)) ∈ chunkPairs1 := by
    rw [← chunkEq1]
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  exact chunkMem1 _ hm

private def chunkPairs2 : List (ℕ × ℕ) := [(125593453, 1121079259), (131208391, 1153242061), (132230569, 1189997623), (137845159, 1222160773), (143460829, 1254322843), (144481651, 1291079761), (150097501, 1323241651), (151118683, 1359998209), (156733903, 1392160729), (162349501, 1424322871), (163371049, 1461079063), (168986449, 1493241403), (170008231, 1529997361), (175622773, 1562160559), (181238521, 1594322551), (182259463, 1631079349)]
private theorem chunkEq2 : (List.range 16).map (fun m => (lowerAddress (32 + m + 1), familyTarget (32 + m + 1) - lowerAddress (32 + m + 1))) = chunkPairs2 := rfl
private theorem chunkMem2 : ∀ p ∈ chunkPairs2, p.1.Prime ∧ p.2.Prime := by
  intro p hp
  simp only [chunkPairs2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals
    primality (cert := .witnesses [
      .lucas {root := 2, primeFactors := [2, 3, 13, 17, 877]}, .lucas {root := 2, primeFactors := [2, 3, 3488707]}, .lucas {root := 23, primeFactors := [2, 3, 5]},
      .lucas {root := 2, primeFactors := [2, 3, 13, 739, 2161]}, .lucas {root := 6, primeFactors := [2, 3, 5, 53, 173]}, .lucas {root := 2, primeFactors := [2, 3, 5, 79, 811]},
      .lucas {root := 2, primeFactors := [2, 3, 5, 19220701]}, .lucas {root := 2, primeFactors := [2, 307]}, .lucas {root := 2, primeFactors := [2, 3, 83]},
      .lucas {root := 19, primeFactors := [2, 3, 1229, 4483]}, .lucas {root := 2, primeFactors := [2, 5, 821]}, .lucas {root := 5, primeFactors := [2, 61, 16421]},
      .lucas {root := 3, primeFactors := [2, 3, 11, 2003363]}, .lucas {root := 6, primeFactors := [2, 3, 11, 31, 89, 757]}, .lucas {root := 2, primeFactors := [2, 5, 47, 109]},
      .lucas {root := 2, primeFactors := [2, 102461]}, .lucas {root := 5, primeFactors := [2, 3, 7, 71, 204923]}, .lucas {root := 7, primeFactors := [2, 3, 251]},
      .lucas {root := 2, primeFactors := [2, 3, 7, 27109]}, .lucas {root := 10, primeFactors := [2, 3, 7, 13]}, .lucas {root := 5, primeFactors := [2, 3, 13, 409, 6553]},
      .lucas {root := 3, primeFactors := [2, 3, 209053807]}, .lucas {root := 2, primeFactors := [2, 3, 5, 97, 331]}, .lucas {root := 2, primeFactors := [2, 3, 5, 963211]},
      .lucas {root := 7, primeFactors := [2, 3, 5, 17, 293]}, .lucas {root := 2, primeFactors := [2, 3, 298861]}, .lucas {root := 14, primeFactors := [2, 3, 5, 5379499]},
      .lucas {root := 2, primeFactors := [2, 3, 5, 7, 953]}, .lucas {root := 3, primeFactors := [2, 179]}, .lucas {root := 2, primeFactors := [2, 3, 19, 1433]},
      .lucas {root := 2, primeFactors := [2, 3, 163363]}, .lucas {root := 3, primeFactors := [2, 3, 5, 980179]}, .lucas {root := 3, primeFactors := [2, 43]},
      .lucas {root := 2, primeFactors := [2, 3, 11, 13, 176129]}, .lucas {root := 11, primeFactors := [2, 11, 109]}, .lucas {root := 7, primeFactors := [2, 2399]},
      .lucas {root := 7, primeFactors := [2, 3, 41, 4799]}, .lucas {root := 19, primeFactors := [2, 3, 71]}, .lucas {root := 3, primeFactors := [2, 3, 13, 131, 5113]},
      .lucas {root := 2, primeFactors := [2, 31, 83]}, .lucas {root := 7, primeFactors := [2, 5, 7, 23, 5147]}, .lucas {root := 13, primeFactors := [2, 3, 7, 8286671]},
      .lucas {root := 3, primeFactors := [2, 83, 163]}, .lucas {root := 2, primeFactors := [2, 3, 5, 108233]}, .lucas {root := 2, primeFactors := [2, 19, 23, 157, 173]},
      .lucas {root := 6, primeFactors := [2, 3, 5, 47477429]}, .lucas {root := 3, primeFactors := [2, 3, 23, 107, 461]}, .lucas {root := 11, primeFactors := [2, 3, 6807127]},
      .lucas {root := 22, primeFactors := [2, 3, 5, 89]}, .lucas {root := 3, primeFactors := [2, 5, 26701]}, .lucas {root := 3, primeFactors := [2, 3, 19, 4272161]},
      .lucas {root := 3, primeFactors := [2, 3, 241]}, .lucas {root := 17, primeFactors := [2, 3, 811, 1447]}, .lucas {root := 6, primeFactors := [2, 3, 11, 929]},
      .lucas {root := 2, primeFactors := [2, 3, 41, 6070087]}, .lucas {root := 3, primeFactors := [2, 3, 13, 97, 107]}, .lucas {root := 7, primeFactors := [2, 3, 5, 7, 809563]},
      .lucas {root := 3, primeFactors := [2, 13, 23]}, .lucas {root := 5, primeFactors := [2, 3, 2393]}, .lucas {root := 22, primeFactors := [2, 3, 5, 37, 172297]},
      .lucas {root := 3, primeFactors := [2, 3, 17, 283]}, .lucas {root := 5, primeFactors := [2, 3, 13, 86599]}, .lucas {root := 2, primeFactors := [2, 3, 41, 43]},
      .lucas {root := 6, primeFactors := [2, 3, 21157]}, .lucas {root := 3, primeFactors := [2, 3, 7, 293, 126943]}, .lucas {root := 22, primeFactors := [2, 3, 5, 7, 29, 31]},
      .lucas {root := 19, primeFactors := [2, 3, 5, 1510321]}, .lucas {root := 11, primeFactors := [2, 3, 127]}, .lucas {root := 2, primeFactors := [2, 7, 83, 3049]},
      .lucas {root := 12, primeFactors := [2, 3, 5, 3542939]}, .lucas {root := 10, primeFactors := [2, 3, 5, 263]}, .lucas {root := 3, primeFactors := [2, 3, 7, 11, 394501]},
      .lucas {root := 2, primeFactors := [2, 7, 11, 193]}, .lucas {root := 2, primeFactors := [2, 3, 17, 269, 29723]}])
private theorem chunkPrimes2 (j : ℕ) (hj : j < 16) :
    (lowerAddress (32 + j + 1)).Prime ∧ (familyTarget (32 + j + 1) - lowerAddress (32 + j + 1)).Prime := by
  have hm : (lowerAddress (32 + j + 1), familyTarget (32 + j + 1) - lowerAddress (32 + j + 1)) ∈ chunkPairs2 := by
    rw [← chunkEq2]
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  exact chunkMem2 _ hm

private def chunkPairs3 : List (ℕ × ℕ) := [(187875673, 1663240879), (188896441, 1699997851), (194512573, 1732159459), (200127409, 1764322363), (201148291, 1801079221), (206764303, 1833240949), (207785041, 1869997951), (213400573, 1902160159), (219016123, 1934322349), (220037131, 1971079081), (225652753, 2003241199), (226674211, 2039997481), (232289389, 2072160043), (237905053, 2104322119), (238926169, 2141078743), (244541623, 2173241029)]
private theorem chunkEq3 : (List.range 16).map (fun m => (lowerAddress (48 + m + 1), familyTarget (48 + m + 1) - lowerAddress (48 + m + 1))) = chunkPairs3 := rfl
private theorem chunkMem3 : ∀ p ∈ chunkPairs3, p.1.Prime ∧ p.2.Prime := by
  intro p hp
  simp only [chunkPairs3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals
    primality (cert := .witnesses [
      .lucas {root := 5, primeFactors := [2, 7, 83]}, .lucas {root := 5, primeFactors := [2, 3, 53, 127, 1163]}, .lucas {root := 11, primeFactors := [2, 3, 13, 79, 769]},
      .lucas {root := 5, primeFactors := [2, 17, 643]}, .lucas {root := 5, primeFactors := [2, 3, 21863]}, .lucas {root := 7, primeFactors := [2, 3, 5, 1574137]},
      .lucas {root := 3, primeFactors := [2, 3, 5, 73]}, .lucas {root := 3, primeFactors := [2, 3, 5, 23, 164251]}, .lucas {root := 26, primeFactors := [2, 5, 37, 859]},
      .lucas {root := 5, primeFactors := [2, 3, 17, 317831]}, .lucas {root := 2, primeFactors := [2, 3, 97, 347, 953]}, .lucas {root := 7, primeFactors := [2, 3, 5, 13]},
      .lucas {root := 19, primeFactors := [2, 3, 13, 137, 2341]}, .lucas {root := 7, primeFactors := [2, 719]}, .lucas {root := 5, primeFactors := [2, 3, 1439]},
      .lucas {root := 2, primeFactors := [2, 25903]}, .lucas {root := 11, primeFactors := [2, 43, 103613]}, .lucas {root := 2, primeFactors := [2, 3, 11, 8910719]},
      .lucas {root := 5, primeFactors := [2, 7, 41]}, .lucas {root := 3, primeFactors := [2, 3, 5, 7, 139, 2297]}, .lucas {root := 2, primeFactors := [2, 23, 151]},
      .lucas {root := 6, primeFactors := [2, 3, 5, 29, 149, 6947]}, .lucas {root := 6, primeFactors := [2, 3, 5, 29, 233]}, .lucas {root := 3, primeFactors := [2, 3, 17, 2027101]},
      .lucas {root := 17, primeFactors := [2, 3, 5, 7]}, .lucas {root := 2, primeFactors := [2, 3, 7, 11, 787, 2521]}, .lucas {root := 2, primeFactors := [2, 47, 307]},
      .lucas {root := 10, primeFactors := [2, 3, 5, 28859]}, .lucas {root := 11, primeFactors := [2, 3, 5, 865771]}, .lucas {root := 17, primeFactors := [2, 5, 7, 31, 383]},
      .lucas {root := 6, primeFactors := [2, 3, 5, 4155551]}, .lucas {root := 6, primeFactors := [2, 3, 7, 11, 41, 43, 131]}, .lucas {root := 3, primeFactors := [2, 17, 109]},
      .lucas {root := 11, primeFactors := [2, 3, 17, 37, 504017]}, .lucas {root := 2, primeFactors := [2, 3, 479, 977]}, .lucas {root := 3, primeFactors := [2, 3, 13, 2807899]},
      .lucas {root := 2, primeFactors := [2, 3, 7, 29, 137]}, .lucas {root := 3, primeFactors := [2, 3, 23, 166867]}, .lucas {root := 6, primeFactors := [2, 3, 7, 23027647]},
      .lucas {root := 2, primeFactors := [2, 5, 193]}, .lucas {root := 2, primeFactors := [2, 3, 1931]}, .lucas {root := 2, primeFactors := [2, 3, 5, 211, 11587]},
      .lucas {root := 13, primeFactors := [2, 3, 233]}, .lucas {root := 17, primeFactors := [2, 3, 5, 59, 199, 1399]}, .lucas {root := 5, primeFactors := [2, 3, 13, 149, 809]},
      .lucas {root := 3, primeFactors := [2, 11, 97]}, .lucas {root := 6, primeFactors := [2, 3, 7, 37, 151, 8537]}, .lucas {root := 2, primeFactors := [2, 3, 11, 13, 17]},
      .lucas {root := 3, primeFactors := [2, 3, 5, 7, 37, 29173]}, .lucas {root := 31, primeFactors := [2, 3, 5, 89, 251, 761]}, .lucas {root := 5, primeFactors := [2, 3]},
      .lucas {root := 3, primeFactors := [2, 7, 2917]}, .lucas {root := 11, primeFactors := [2, 3, 79, 81677]}, .lucas {root := 6, primeFactors := [2, 3, 433, 607]},
      .lucas {root := 3, primeFactors := [2, 3, 73, 4730959]}, .lucas {root := 7, primeFactors := [2, 3, 149]}, .lucas {root := 5, primeFactors := [2, 3, 7, 11, 257473]},
      .lucas {root := 2, primeFactors := [2, 3, 173]}, .lucas {root := 5, primeFactors := [2, 3, 6229]}, .lucas {root := 3, primeFactors := [2, 3, 149497]},
      .lucas {root := 6, primeFactors := [2, 3, 17, 23, 896983]}, .lucas {root := 3, primeFactors := [2, 431]}, .lucas {root := 2, primeFactors := [2, 3449]},
      .lucas {root := 19, primeFactors := [2, 3, 13, 37, 6899]}, .lucas {root := 2, primeFactors := [2, 3, 31]}, .lucas {root := 2, primeFactors := [2, 5, 1117]},
      .lucas {root := 3, primeFactors := [2, 11, 11171]}, .lucas {root := 3, primeFactors := [2, 3, 11, 10813529]}, .lucas {root := 19, primeFactors := [2, 19, 41]},
      .lucas {root := 3, primeFactors := [2, 3, 5, 67]}, .lucas {root := 3, primeFactors := [2, 3, 13, 1559, 2011]}, .lucas {root := 2, primeFactors := [2, 3, 971]},
      .lucas {root := 19, primeFactors := [2, 3, 5, 5827]}, .lucas {root := 10, primeFactors := [2, 3, 7, 37, 699241]}])
private theorem chunkPrimes3 (j : ℕ) (hj : j < 16) :
    (lowerAddress (48 + j + 1)).Prime ∧ (familyTarget (48 + j + 1) - lowerAddress (48 + j + 1)).Prime := by
  have hm : (lowerAddress (48 + j + 1), familyTarget (48 + j + 1) - lowerAddress (48 + j + 1)) ∈ chunkPairs3 := by
    rw [← chunkEq3]
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  exact chunkMem3 _ hm

private def chunkPairs4 : List (ℕ × ℕ) := [(245562781, 2209997611), (251178691, 2242159441), (256793881, 2274321991), (257815333, 2311078279), (263431153, 2343240199), (264451501, 2379997591), (270067153, 2412159679), (275683351, 2444321221), (276704641, 2481077671), (282319363, 2513240689), (283340389, 2549997403), (288956149, 2582159383), (294571909, 2614321363), (295592629, 2651078383), (301208251, 2683240501), (302229313, 2719997179)]
private theorem chunkEq4 : (List.range 16).map (fun m => (lowerAddress (64 + m + 1), familyTarget (64 + m + 1) - lowerAddress (64 + m + 1))) = chunkPairs4 := rfl
private theorem chunkMem4 : ∀ p ∈ chunkPairs4, p.1.Prime ∧ p.2.Prime := by
  intro p hp
  simp only [chunkPairs4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals
    primality (cert := .witnesses [
      .lucas {root := 2, primeFactors := [2, 3, 5, 31, 47, 53]}, .lucas {root := 3, primeFactors := [2, 37]}, .lucas {root := 2, primeFactors := [2, 9473]},
      .lucas {root := 2, primeFactors := [2, 3, 18947]}, .lucas {root := 13, primeFactors := [2, 3, 113683]}, .lucas {root := 2, primeFactors := [2, 3, 5, 24555529]},
      .lucas {root := 7, primeFactors := [2, 3, 19, 43, 61]}, .lucas {root := 2, primeFactors := [2, 3, 5, 7, 1196089]}, .lucas {root := 11, primeFactors := [2, 3, 7]},
      .lucas {root := 13, primeFactors := [2, 3, 5, 47, 197, 1009]}, .lucas {root := 13, primeFactors := [2, 3, 5, 7, 347, 881]}, .lucas {root := 7, primeFactors := [2, 3, 41, 61]},
      .lucas {root := 6, primeFactors := [2, 3, 5, 421, 180073]}, .lucas {root := 11, primeFactors := [2, 3, 5, 349]}, .lucas {root := 5, primeFactors := [2, 3, 19, 125641]},
      .lucas {root := 3, primeFactors := [2, 23, 31, 367]}, .lucas {root := 3, primeFactors := [2, 3, 385179713]}, .lucas {root := 19, primeFactors := [2, 3, 5, 37]},
      .lucas {root := 5, primeFactors := [2, 3, 103, 17761]}, .lucas {root := 29, primeFactors := [2, 3, 17]}, .lucas {root := 6, primeFactors := [2, 3, 13, 101, 33049]},
      .lucas {root := 14, primeFactors := [2, 5, 103]}, .lucas {root := 6, primeFactors := [2, 3, 5, 19, 1031]}, .lucas {root := 5, primeFactors := [2, 3, 59, 257]},
      .lucas {root := 2, primeFactors := [2, 109, 181957]}, .lucas {root := 11, primeFactors := [2, 3, 5, 79333253]}, .lucas {root := 10, primeFactors := [2, 3, 5, 151]},
      .lucas {root := 3, primeFactors := [2, 3, 23, 40771]}, .lucas {root := 5, primeFactors := [2, 3, 5626399]}, .lucas {root := 3, primeFactors := [2, 29, 701]},
      .lucas {root := 3, primeFactors := [2, 3, 103, 1301057]}, .lucas {root := 2, primeFactors := [2, 5, 17, 569]}, .lucas {root := 3, primeFactors := [2, 3, 5, 19, 96731]},
      .lucas {root := 3, primeFactors := [2, 17, 73]}, .lucas {root := 7, primeFactors := [2, 3, 5, 11, 373, 9929]}, .lucas {root := 17, primeFactors := [2, 3, 5, 67, 239]},
      .lucas {root := 3, primeFactors := [2, 103, 107]}, .lucas {root := 7, primeFactors := [2, 7, 88169]}, .lucas {root := 3, primeFactors := [2, 3, 5, 67, 1234367]},
      .lucas {root := 7, primeFactors := [2, 3]}, .lucas {root := 2, primeFactors := [2, 3, 13, 349, 3457]}, .lucas {root := 2, primeFactors := [2, 5, 17, 41]},
      .lucas {root := 13, primeFactors := [2, 3, 7, 29, 37, 6971]}, .lucas {root := 2, primeFactors := [2, 5, 11, 23]}, .lucas {root := 6, primeFactors := [2, 3, 19, 491, 2531]},
      .lucas {root := 3, primeFactors := [2, 3, 5, 13]}, .lucas {root := 5, primeFactors := [2, 3, 19, 59]}, .lucas {root := 3, primeFactors := [2, 3, 10531, 40357]},
      .lucas {root := 2, primeFactors := [2, 23, 67, 601]}, .lucas {root := 7, primeFactors := [2, 3, 13, 1852283]}, .lucas {root := 2, primeFactors := [2, 7, 79]},
      .lucas {root := 6, primeFactors := [2, 3, 11, 71, 83, 2213]}, .lucas {root := 11, primeFactors := [2, 23, 73]}, .lucas {root := 2, primeFactors := [2, 3, 7, 3359]},
      .lucas {root := 10, primeFactors := [2, 3, 29, 282157]}, .lucas {root := 5, primeFactors := [2, 7, 41]}, .lucas {root := 2, primeFactors := [2, 29, 109]},
      .lucas {root := 10, primeFactors := [2, 3, 5, 6323]}, .lucas {root := 5, primeFactors := [2, 3, 2297, 189691]}, .lucas {root := 2, primeFactors := [2, 953]},
      .lucas {root := 6, primeFactors := [2, 3, 269]}, .lucas {root := 2, primeFactors := [2, 3229]}, .lucas {root := 2, primeFactors := [2, 3, 1907, 12917]},
      .lucas {root := 10, primeFactors := [2, 3]}, .lucas {root := 3, primeFactors := [2, 3, 19, 83]}, .lucas {root := 7, primeFactors := [2, 3, 1297, 9463]},
      .lucas {root := 3, primeFactors := [2, 3, 441846397]}, .lucas {root := 2, primeFactors := [2, 3, 7, 683]}, .lucas {root := 2, primeFactors := [2, 3, 5, 7, 57373]},
      .lucas {root := 2, primeFactors := [2, 13, 107, 643]}, .lucas {root := 6, primeFactors := [2, 3, 5, 1788827]}, .lucas {root := 5, primeFactors := [2, 13, 131]},
      .lucas {root := 2, primeFactors := [2, 3, 3407]}, .lucas {root := 15, primeFactors := [2, 3, 7, 11, 20443]}, .lucas {root := 3, primeFactors := [2, 5, 811]},
      .lucas {root := 3, primeFactors := [2, 3, 32441]}, .lucas {root := 2, primeFactors := [2, 3, 17, 137, 194647]}])
private theorem chunkPrimes4 (j : ℕ) (hj : j < 16) :
    (lowerAddress (64 + j + 1)).Prime ∧ (familyTarget (64 + j + 1) - lowerAddress (64 + j + 1)).Prime := by
  have hm : (lowerAddress (64 + j + 1), familyTarget (64 + j + 1) - lowerAddress (64 + j + 1)) ∈ chunkPairs4 := by
    rw [← chunkEq4]
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  exact chunkMem4 _ hm

private def chunkPairs5 : List (ℕ × ℕ) := [(307845073, 2752159159), (313460473, 2784321499), (314481619, 2821078093), (320097259, 2853240193), (321118531, 2889996661), (326733871, 2922159061), (332349373, 2954321299), (333370351, 2991078061), (338986321, 3023239831), (340007179, 3059996713), (345623449, 3092158183), (351238213, 3124321159), (352259623, 3161077489), (357874999, 3193239853), (358896211, 3229996381), (364511479, 3262158853)]
private theorem chunkEq5 : (List.range 16).map (fun m => (lowerAddress (80 + m + 1), familyTarget (80 + m + 1) - lowerAddress (80 + m + 1))) = chunkPairs5 := rfl
private theorem chunkMem5 : ∀ p ∈ chunkPairs5, p.1.Prime ∧ p.2.Prime := by
  intro p hp
  simp only [chunkPairs5, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals
    primality (cert := .witnesses [
      .lucas {root := 7, primeFactors := [2, 5, 7, 509]}, .lucas {root := 2, primeFactors := [2, 3, 178151]}, .lucas {root := 5, primeFactors := [2, 3, 2137813]},
      .lucas {root := 3, primeFactors := [2, 3, 61, 349]}, .lucas {root := 3, primeFactors := [2, 3, 7, 19, 1149607]}, .lucas {root := 14, primeFactors := [2, 5, 103]},
      .lucas {root := 5, primeFactors := [2, 1031]}, .lucas {root := 17, primeFactors := [2, 3, 13, 487, 2063]}, .lucas {root := 2, primeFactors := [2, 31, 83]},
      .lucas {root := 7, primeFactors := [2, 5, 7, 23, 5147]}, .lucas {root := 3, primeFactors := [2, 8286671]}, .lucas {root := 3, primeFactors := [2, 3, 7, 66293369]},
      .lucas {root := 2, primeFactors := [2, 3, 11, 43, 859]}, .lucas {root := 3, primeFactors := [2, 3, 13, 61]}, .lucas {root := 5, primeFactors := [2, 3, 7]},
      .lucas {root := 2, primeFactors := [2, 3, 7, 4759, 7057]}, .lucas {root := 3, primeFactors := [2, 3, 19, 43]}, .lucas {root := 2, primeFactors := [2, 3, 13, 31, 4903]},
      .lucas {root := 3, primeFactors := [2, 5, 13, 433]}, .lucas {root := 10, primeFactors := [2, 3, 11, 225161]}, .lucas {root := 3, primeFactors := [2, 3, 71]},
      .lucas {root := 3, primeFactors := [2, 523]}, .lucas {root := 3, primeFactors := [2, 3, 5, 1279, 8369]}, .lucas {root := 5, primeFactors := [2, 11, 73]},
      .lucas {root := 2, primeFactors := [2, 3, 5, 97, 103, 1607]}, .lucas {root := 3, primeFactors := [2, 7, 41, 179]}, .lucas {root := 3, primeFactors := [2, 3, 5, 53, 205493]},
      .lucas {root := 22, primeFactors := [2, 3, 5, 89]}, .lucas {root := 2, primeFactors := [2, 19, 26701]}, .lucas {root := 3, primeFactors := [2, 2029277]},
      .lucas {root := 34, primeFactors := [2, 3, 5, 16234217]}, .lucas {root := 2, primeFactors := [2, 3, 37, 83]}, .lucas {root := 5, primeFactors := [2, 3, 167, 18427]},
      .lucas {root := 2, primeFactors := [2, 709]}, .lucas {root := 5, primeFactors := [2, 3, 1607]}, .lucas {root := 2, primeFactors := [2, 3, 2837, 57853]},
      .lucas {root := 5, primeFactors := [2, 3, 257]}, .lucas {root := 2, primeFactors := [2, 1543]}, .lucas {root := 2, primeFactors := [2, 6173]},
      .lucas {root := 2, primeFactors := [2, 5, 12347]}, .lucas {root := 3, primeFactors := [2, 3, 5, 246941]}, .lucas {root := 6, primeFactors := [2, 5, 11, 13, 491]},
      .lucas {root := 2, primeFactors := [2, 3, 5, 71, 702131]}, .lucas {root := 2, primeFactors := [2, 5, 19]}, .lucas {root := 17, primeFactors := [2, 3, 5, 743, 1901]},
      .lucas {root := 3, primeFactors := [2, 3, 13, 29, 149]}, .lucas {root := 3, primeFactors := [2, 3, 5, 13, 23, 337039]}, .lucas {root := 2, primeFactors := [2, 3, 7, 41, 67, 421]},
      .lucas {root := 3, primeFactors := [2, 5, 179]}, .lucas {root := 13, primeFactors := [2, 3, 29, 307, 14321]}, .lucas {root := 2, primeFactors := [2, 3, 7, 29]},
      .lucas {root := 7, primeFactors := [2, 3, 563, 25579]}, .lucas {root := 7, primeFactors := [2, 3, 5]}, .lucas {root := 5, primeFactors := [2, 3, 283, 809, 2251]},
      .lucas {root := 2, primeFactors := [2, 11, 37, 461]}, .lucas {root := 2, primeFactors := [2, 3, 13, 750509]}, .lucas {root := 3, primeFactors := [2, 211, 347]},
      .lucas {root := 3, primeFactors := [2, 3, 7, 127, 585737]}, .lucas {root := 5, primeFactors := [2, 3, 11, 13, 107, 1279]}, .lucas {root := 7, primeFactors := [2, 3, 29, 151, 557]},
      .lucas {root := 3, primeFactors := [2, 3, 271]}, .lucas {root := 2, primeFactors := [2, 3, 5, 47, 1627]}, .lucas {root := 3, primeFactors := [2, 3, 13, 4588141]},
      .lucas {root := 3, primeFactors := [2, 5, 251]}, .lucas {root := 2, primeFactors := [2, 73, 5021]}, .lucas {root := 2, primeFactors := [2, 3, 11, 733067]},
      .lucas {root := 3, primeFactors := [2, 23, 823]}, .lucas {root := 2, primeFactors := [2, 3, 5, 79, 151433]}, .lucas {root := 11, primeFactors := [2, 3, 7, 19]},
      .lucas {root := 7, primeFactors := [2, 3]}, .lucas {root := 6, primeFactors := [2, 3, 5, 13, 1597, 2593]}, .lucas {root := 3, primeFactors := [2, 571]},
      .lucas {root := 13, primeFactors := [2, 3, 61, 109, 9137]}, .lucas {root := 11, primeFactors := [2, 3, 7, 653]}, .lucas {root := 2, primeFactors := [2, 3, 59, 4607569]}])
private theorem chunkPrimes5 (j : ℕ) (hj : j < 16) :
    (lowerAddress (80 + j + 1)).Prime ∧ (familyTarget (80 + j + 1) - lowerAddress (80 + j + 1)).Prime := by
  have hm : (lowerAddress (80 + j + 1), familyTarget (80 + j + 1) - lowerAddress (80 + j + 1)) ∈ chunkPairs5 := by
    rw [← chunkEq5]
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  exact chunkMem5 _ hm

private def chunkPairs6 : List (ℕ × ℕ) := [(370127113, 3294320959), (371148103, 3331077709), (376764331, 3363239221), (377785159, 3399996133), (383400739, 3432158293), (389016373, 3464320399), (390037129, 3501077383), (395652571, 3533239681), (396674023, 3569995969), (402290269, 3602157463), (407904961, 3634320511), (408926521, 3671076691), (414541681, 3703239271), (415562629, 3739996063), (421178299, 3772158133), (426793849, 3804320323)]
private theorem chunkEq6 : (List.range 16).map (fun m => (lowerAddress (96 + m + 1), familyTarget (96 + m + 1) - lowerAddress (96 + m + 1))) = chunkPairs6 := rfl
private theorem chunkMem6 : ∀ p ∈ chunkPairs6, p.1.Prime ∧ p.2.Prime := by
  intro p hp
  simp only [chunkPairs6, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals
    primality (cert := .witnesses [
      .lucas {root := 11, primeFactors := [2, 3, 5]}, .lucas {root := 2, primeFactors := [2, 23, 31]}, .lucas {root := 2, primeFactors := [2, 3, 1427]},
      .lucas {root := 5, primeFactors := [2, 3, 1801, 8563]}, .lucas {root := 3, primeFactors := [2, 3, 179, 239]}, .lucas {root := 3, primeFactors := [2, 3, 23, 31, 256687]},
      .lucas {root := 6, primeFactors := [2, 3, 13, 23, 127, 181]}, .lucas {root := 2, primeFactors := [2, 653]}, .lucas {root := 2, primeFactors := [2, 5, 37, 41]},
      .lucas {root := 6, primeFactors := [2, 3, 7, 1307, 30341]}, .lucas {root := 5, primeFactors := [2, 7, 11, 13]}, .lucas {root := 2, primeFactors := [2, 3, 5, 11, 19, 2003]},
      .lucas {root := 3, primeFactors := [2, 3, 5, 12558811]}, .lucas {root := 2, primeFactors := [2, 3, 5, 7, 17]}, .lucas {root := 7, primeFactors := [2, 3, 5, 11, 1427, 3571]},
      .lucas {root := 10, primeFactors := [2, 3]}, .lucas {root := 3, primeFactors := [2, 3, 29, 1297]}, .lucas {root := 3, primeFactors := [2, 3, 31, 2031103]},
      .lucas {root := 2, primeFactors := [2, 3, 199]}, .lucas {root := 3, primeFactors := [2, 5, 19]}, .lucas {root := 2, primeFactors := [2, 3, 13, 2389, 3041]},
      .lucas {root := 2, primeFactors := [2, 3, 7, 61, 83, 601]}, .lucas {root := 13, primeFactors := [2, 29, 211]}, .lucas {root := 3, primeFactors := [2, 23, 127]},
      .lucas {root := 2, primeFactors := [2, 3, 12239, 23369]}, .lucas {root := 2, primeFactors := [2, 73, 353]}, .lucas {root := 2, primeFactors := [2, 3, 17, 37, 51539]},
      .lucas {root := 3, primeFactors := [2, 3, 67, 811]}, .lucas {root := 7, primeFactors := [2, 3, 7, 11, 23, 326023]}, .lucas {root := 7, primeFactors := [2, 3, 13, 23, 37, 113]},
      .lucas {root := 2, primeFactors := [2, 509]}, .lucas {root := 7, primeFactors := [2, 1019]}, .lucas {root := 3, primeFactors := [2, 271, 2039]},
      .lucas {root := 6, primeFactors := [2, 3, 11, 17682209]}, .lucas {root := 2, primeFactors := [2, 3, 31]}, .lucas {root := 5, primeFactors := [2, 13, 227]},
      .lucas {root := 5, primeFactors := [2, 5903]}, .lucas {root := 2, primeFactors := [2, 3, 5, 1117, 11807]}, .lucas {root := 22, primeFactors := [2, 3, 5, 19]},
      .lucas {root := 17, primeFactors := [2, 3, 5, 269, 6841]}, .lucas {root := 2, primeFactors := [2, 3, 311]}, .lucas {root := 2, primeFactors := [2, 3, 347]},
      .lucas {root := 3, primeFactors := [2, 3, 17, 1867, 2083]}, .lucas {root := 2, primeFactors := [2, 29, 181]}, .lucas {root := 13, primeFactors := [2, 3, 7, 11, 23, 10499]},
      .lucas {root := 13, primeFactors := [2, 5, 17, 97, 107]}, .lucas {root := 6, primeFactors := [2, 3, 19, 1764431]}, .lucas {root := 7, primeFactors := [2, 3, 5, 7]},
      .lucas {root := 3, primeFactors := [2, 5, 7, 17]}, .lucas {root := 3, primeFactors := [2, 23801]}, .lucas {root := 6, primeFactors := [2, 3, 1051, 190409]},
      .lucas {root := 5, primeFactors := [2, 3, 167]}, .lucas {root := 22, primeFactors := [2, 3, 5, 53, 8017]}, .lucas {root := 3, primeFactors := [2, 3, 5, 53, 233]},
      .lucas {root := 3, primeFactors := [2, 3, 5, 109, 370471]}, .lucas {root := 2, primeFactors := [2, 3, 709]}, .lucas {root := 7, primeFactors := [2, 3, 5, 89, 12763]},
      .lucas {root := 5, primeFactors := [2, 3, 641]}, .lucas {root := 3, primeFactors := [2, 3, 5, 23, 461, 3847]}, .lucas {root := 13, primeFactors := [2, 3, 5, 7, 443, 557]},
      .lucas {root := 11, primeFactors := [2, 5, 811]}, .lucas {root := 3, primeFactors := [2, 3, 5, 19, 89, 8111]}, .lucas {root := 2, primeFactors := [2, 7, 379]},
      .lucas {root := 22, primeFactors := [2, 3, 13, 251, 10613]}, .lucas {root := 7, primeFactors := [2, 3, 31]}, .lucas {root := 3, primeFactors := [2, 3, 11, 19, 167, 5953]},
      .lucas {root := 5, primeFactors := [2, 3, 13, 173]}, .lucas {root := 7, primeFactors := [2, 17, 121447]}, .lucas {root := 2, primeFactors := [2, 3, 17, 4129199]},
      .lucas {root := 3, primeFactors := [2, 3, 5, 31, 307, 367]}, .lucas {root := 2, primeFactors := [2, 3, 314346511]}, .lucas {root := 7, primeFactors := [2, 5, 211]},
      .lucas {root := 7, primeFactors := [2, 3, 2111]}, .lucas {root := 7, primeFactors := [2, 3, 13, 1367929]}, .lucas {root := 2, primeFactors := [2, 3, 5, 29]},
      .lucas {root := 2, primeFactors := [2, 89, 1741]}, .lucas {root := 2, primeFactors := [2, 31, 309899]}, .lucas {root := 5, primeFactors := [2, 3, 11, 19213739]}])
private theorem chunkPrimes6 (j : ℕ) (hj : j < 16) :
    (lowerAddress (96 + j + 1)).Prime ∧ (familyTarget (96 + j + 1) - lowerAddress (96 + j + 1)).Prime := by
  have hm : (lowerAddress (96 + j + 1), familyTarget (96 + j + 1) - lowerAddress (96 + j + 1)) ∈ chunkPairs6 := by
    rw [← chunkEq6]
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  exact chunkMem6 _ hm

private def chunkPairs7 : List (ℕ × ℕ) := [(427814713, 3841077199), (433431109, 3873238543), (434451781, 3909995611), (440066959, 3942158173), (445682749, 3974320123), (446704243, 4011076369), (452319253, 4043239099), (453340423, 4079995669), (458955841, 4112157991), (464571439, 4144320133), (465592609, 4181076703), (471208069, 4213238983), (472229209, 4249995583), (477844921, 4282157611), (483460723, 4314319549), (484481353, 4351076659)]
private theorem chunkEq7 : (List.range 16).map (fun m => (lowerAddress (112 + m + 1), familyTarget (112 + m + 1) - lowerAddress (112 + m + 1))) = chunkPairs7 := rfl
private theorem chunkMem7 : ∀ p ∈ chunkPairs7, p.1.Prime ∧ p.2.Prime := by
  intro p hp
  simp only [chunkPairs7, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals
    primality (cert := .witnesses [
      .lucas {root := 2, primeFactors := [2, 11, 17, 47]}, .lucas {root := 11, primeFactors := [2, 17579]}, .lucas {root := 10, primeFactors := [2, 3, 13, 35159]},
      .lucas {root := 5, primeFactors := [2, 599, 787]}, .lucas {root := 15, primeFactors := [2, 3, 7, 97, 942827]}, .lucas {root := 3, primeFactors := [2, 5, 13, 23]},
      .lucas {root := 2, primeFactors := [2, 3, 11, 61, 5981]}, .lucas {root := 2, primeFactors := [2, 11, 17, 467]}, .lucas {root := 2, primeFactors := [2, 11, 174659]},
      .lucas {root := 7, primeFactors := [2, 7, 7684997]}, .lucas {root := 11, primeFactors := [2, 107589959]}, .lucas {root := 3, primeFactors := [2, 3, 215179919]},
      .lucas {root := 3, primeFactors := [2, 97]}, .lucas {root := 3, primeFactors := [2, 3, 1553]}, .lucas {root := 22, primeFactors := [2, 3, 5, 7, 37, 9319]},
      .lucas {root := 2, primeFactors := [2, 31, 43]}, .lucas {root := 3, primeFactors := [2, 509]}, .lucas {root := 6, primeFactors := [2, 3, 4073]},
      .lucas {root := 3, primeFactors := [2, 3, 5, 5333, 24439]}, .lucas {root := 11, primeFactors := [2, 3, 563]}, .lucas {root := 3, primeFactors := [2, 3, 23, 59, 54049]},
      .lucas {root := 11, primeFactors := [2, 3, 83]}, .lucas {root := 2, primeFactors := [2, 3, 509, 645409]}, .lucas {root := 11, primeFactors := [2, 3, 5]},
      .lucas {root := 2, primeFactors := [2, 3, 491, 1801]}, .lucas {root := 2, primeFactors := [2, 3, 7, 5305747]}, .lucas {root := 6, primeFactors := [2, 3, 661]},
      .lucas {root := 7, primeFactors := [2, 5, 3967]}, .lucas {root := 3, primeFactors := [2, 3, 59, 283, 39671]}, .lucas {root := 3, primeFactors := [2, 5, 7, 71]},
      .lucas {root := 3, primeFactors := [2, 3, 107, 695801]}, .lucas {root := 6, primeFactors := [2, 3, 17, 389]}, .lucas {root := 3, primeFactors := [2, 3, 39679]},
      .lucas {root := 7, primeFactors := [2, 3, 13, 714223]}, .lucas {root := 3, primeFactors := [2, 17, 61]}, .lucas {root := 2, primeFactors := [2, 3, 7, 11, 59, 8297]},
      .lucas {root := 2, primeFactors := [2, 809]}, .lucas {root := 7, primeFactors := [2, 3, 5, 17]}, .lucas {root := 19, primeFactors := [2, 1619, 6121]},
      .lucas {root := 29, primeFactors := [2, 19819799]}, .lucas {root := 2, primeFactors := [2, 3, 17, 39639599]}, .lucas {root := 3, primeFactors := [2, 13, 89, 907]},
      .lucas {root := 3, primeFactors := [2, 3, 8395193]}, .lucas {root := 5, primeFactors := [2, 3, 7]}, .lucas {root := 10, primeFactors := [2, 3, 7, 23, 349, 2017]},
      .lucas {root := 26, primeFactors := [2, 3, 5, 7, 163, 419]}, .lucas {root := 2, primeFactors := [2, 17, 37, 227]}, .lucas {root := 2, primeFactors := [2, 5, 571133]},
      .lucas {root := 2, primeFactors := [2, 3, 11422661]}, .lucas {root := 3, primeFactors := [2, 3, 5, 137071933]}, .lucas {root := 5, primeFactors := [2, 3, 13, 19, 151, 173]},
      .lucas {root := 3, primeFactors := [2, 3, 77428573]}, .lucas {root := 2, primeFactors := [2, 3, 5, 13, 19]}, .lucas {root := 3, primeFactors := [2, 5, 233]},
      .lucas {root := 2, primeFactors := [2, 3, 7411, 46601]}, .lucas {root := 22, primeFactors := [2, 3, 5, 7]}, .lucas {root := 7, primeFactors := [2, 3, 13, 37, 3361]},
      .lucas {root := 2, primeFactors := [2, 421, 809]}, .lucas {root := 5, primeFactors := [2, 3, 11, 31, 681179]}, .lucas {root := 2, primeFactors := [2, 71, 823]},
      .lucas {root := 2, primeFactors := [2, 7, 116867]}, .lucas {root := 3, primeFactors := [2, 1636139]}, .lucas {root := 7, primeFactors := [2, 3, 13089113]},
      .lucas {root := 2, primeFactors := [2, 19, 103]}, .lucas {root := 3, primeFactors := [2, 3, 257, 349, 7829]}, .lucas {root := 3, primeFactors := [2, 3, 5, 37]},
      .lucas {root := 23, primeFactors := [2, 3, 11, 179, 3331]}, .lucas {root := 7, primeFactors := [2, 3, 5, 43]}, .lucas {root := 3, primeFactors := [2, 43, 7741]},
      .lucas {root := 7, primeFactors := [2, 3, 7, 19, 5325809]}, .lucas {root := 7, primeFactors := [2, 3, 5, 13]}, .lucas {root := 29, primeFactors := [2, 3, 5, 7, 2341]},
      .lucas {root := 3, primeFactors := [2, 5, 179]}, .lucas {root := 7, primeFactors := [2, 3, 5, 443, 35801]}, .lucas {root := 3, primeFactors := [2, 5, 7, 61]},
      .lucas {root := 2, primeFactors := [2, 3, 17, 37, 42701]}, .lucas {root := 10, primeFactors := [2, 3, 257, 757]}, .lucas {root := 6, primeFactors := [2, 3, 7, 11, 4669177]},
      .lucas {root := 2, primeFactors := [2, 641]}, .lucas {root := 3, primeFactors := [2, 3, 19, 23]}, .lucas {root := 2, primeFactors := [2, 1283, 7867]},
      .lucas {root := 5, primeFactors := [2, 3, 20186723]}, .lucas {root := 21, primeFactors := [2, 3, 23, 53, 59, 3361]}])
private theorem chunkPrimes7 (j : ℕ) (hj : j < 16) :
    (lowerAddress (112 + j + 1)).Prime ∧ (familyTarget (112 + j + 1) - lowerAddress (112 + j + 1)).Prime := by
  have hm : (lowerAddress (112 + j + 1), familyTarget (112 + j + 1) - lowerAddress (112 + j + 1)) ∈ chunkPairs7 := by
    rw [← chunkEq7]
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  exact chunkMem7 _ hm

private theorem endpoints_prime {i : ℕ} (hi : i < 128) :
    (lowerAddress (i + 1)).Prime ∧ (familyTarget (i + 1) - lowerAddress (i + 1)).Prime := by
  rcases lt_or_ge i 16 with h1 | h1
  · simpa using chunkPrimes0 i h1
  · rcases lt_or_ge i 32 with h2 | h2
    · have hc := chunkPrimes1 (i - 16) (Nat.sub_lt_left_of_lt_add h1 h2)
      rwa [Nat.add_sub_cancel' h1] at hc
    · rcases lt_or_ge i 48 with h3 | h3
      · have hc := chunkPrimes2 (i - 32) (Nat.sub_lt_left_of_lt_add h2 h3)
        rwa [Nat.add_sub_cancel' h2] at hc
      · rcases lt_or_ge i 64 with h4 | h4
        · have hc := chunkPrimes3 (i - 48) (Nat.sub_lt_left_of_lt_add h3 h4)
          rwa [Nat.add_sub_cancel' h3] at hc
        · rcases lt_or_ge i 80 with h5 | h5
          · have hc := chunkPrimes4 (i - 64) (Nat.sub_lt_left_of_lt_add h4 h5)
            rwa [Nat.add_sub_cancel' h4] at hc
          · rcases lt_or_ge i 96 with h6 | h6
            · have hc := chunkPrimes5 (i - 80) (Nat.sub_lt_left_of_lt_add h5 h6)
              rwa [Nat.add_sub_cancel' h5] at hc
            · rcases lt_or_ge i 112 with h7 | h7
              · have hc := chunkPrimes6 (i - 96) (Nat.sub_lt_left_of_lt_add h6 h7)
                rwa [Nat.add_sub_cancel' h6] at hc
              · have hc := chunkPrimes7 (i - 112) (Nat.sub_lt_left_of_lt_add h7 hi)
                rwa [Nat.add_sub_cancel' h7] at hc

/-- A single verified gcd permits the square-root least-factor test on every divisor in a batch. -/
theorem prime_of_batch_square_cut {n B N : ℕ} (hn : 2≤n) (hs : n<(B+1)^2)
    (hd : n ∣ N) (hc : Nat.Coprime (Nat.factorial B) N) : n.Prime := by
  by_contra h
  have hne1 : n ≠ 1 := by linarith
  have hp := Nat.minFac_prime hne1
  have hsq : n.minFac^2≤n := by simpa [sq] using Nat.minFac_sq_le_self (by linarith) h
  have hb : n.minFac≤B := by
    by_contra! hlarge
    have hB : B + 1 ≤ n.minFac := Nat.succ_le_of_lt hlarge
    have hpow := Nat.pow_le_pow_left hB 2
    linarith
  have hh := Nat.dvd_gcd (Nat.dvd_factorial hp.pos hb) ((Nat.minFac_dvd n).trans hd)
  rw [hc.gcd_eq_one] at hh
  exact hp.ne_one (Nat.dvd_one.mp hh)

/-- The strict one-sided moment certificate and a prime pair both hold on each of these indices. -/
theorem first_128_centered_margins {t : ℕ} (hlo : 1≤t) (hhi : t≤128) :
    centeredMargin (witnessWidth t) (familyTarget t) ∧ Nonempty (GoldbachPrimePair (familyTarget t)) := by
  have hi : t - 1 < 128 := by
    have hsub := Nat.sub_add_cancel hlo
    linarith
  have h := checkAt_all hi
  have hsub : t - 1 + 1 = t := Nat.sub_add_cancel hlo
  simp only [checkAt, hsub, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hW, hE⟩, hal⟩, hah⟩, hgl⟩, hgh⟩, hs⟩ := h
  have hpr := endpoints_prime hi
  rw [hsub] at hpr
  have hm := (centered_margin_iff_window_pair hW hE).mpr
    ⟨(lowerAddress t, familyTarget t-lowerAddress t), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨mem_primeWindow.mpr ⟨hal, hah, hpr.1⟩,
        mem_primeWindow.mpr ⟨hgl, hgh, hpr.2⟩⟩, hs⟩⟩
  exact ⟨hm, goldbach_of_centered_margin hW hE hm⟩

end ExactFlickerTheorem.Goldbach.Research.ProofPathChecks.CenteredFamilyWitnesses
