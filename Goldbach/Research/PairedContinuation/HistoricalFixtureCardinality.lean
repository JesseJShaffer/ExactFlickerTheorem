import Goldbach.Research.PairedContinuation.HistoricalResidualSupport
import Mathlib.Tactic.Eval
import Mathlib.Tactic.Primality

/-! A finite certificate for all B116 placements in the three unpaid fibers.
Each admissible multiplier has one proposed factorization of its complement.
The kernel verifies every factor, product and multiplier before counting. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.HistoricalPlacementWeights

open Goldbach.OtherLocalLawsAndLimits (isPrimeSqrtExec isPrimeSqrtExec_eq_true_iff_prime)

private def multipliersSlice (E z q lo hi : ℕ) : List ℕ :=
  (List.range' lo (hi - lo)).filter fun r =>
    Nat.blt z q && Nat.beq (r % 2) 1 && Nat.blt (q * r) E

private theorem mem_multipliersSlice {E z q lo hi r : ℕ} :
    r ∈ multipliersSlice E z q lo hi ↔ lo ≤ r ∧ r < hi ∧ z < q ∧ r % 2 = 1 ∧ q * r < E := by
  simp only [multipliersSlice, List.mem_filter, List.mem_range', one_mul,
    Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]
  constructor
  · rintro ⟨⟨i, hi', rfl⟩, ⟨hz, hodd⟩, hlt⟩
    have hlt2 : lo + i < hi := by
      rcases le_or_gt lo hi with hlo | hlo
      · calc lo + i < lo + (hi - lo) := Nat.add_lt_add_left hi' lo
          _ = hi := Nat.add_sub_cancel' hlo
      · have h0 : hi - lo = 0 := Nat.sub_eq_zero_of_le hlo.le
        rw [h0] at hi'; exact absurd hi' (Nat.not_lt_zero _)
    exact ⟨Nat.le_add_right lo i, hlt2, hz, hodd, hlt⟩
  · rintro ⟨hlo, hhi, hrest⟩
    refine ⟨⟨r - lo, Nat.sub_lt_sub_right hlo hhi, (Nat.add_sub_cancel' hlo).symm⟩,
      ⟨hrest.1, hrest.2.1⟩, hrest.2.2⟩

private abbrev Table := List (ℕ × List ℕ)
private def bucket1 : List ℕ := [264353, 273521, 340849, 386017, 407633, 414641, 440497, 471841, 488161, 498497, 519553, 636017, 673201, 706417, 755057, 812401, 867553, 885553, 962257, 997553, 1291489, 1358689, 1401233, 1736369, 1921169, 3220561, 3752641, 4090129, 4427617, 5102593, 5606929, 5665073, 6265393, 7033601, 7253089, 7288049, 7707697, 7917521, 8861729, 8899249, 8966641, 9491201, 10435409, 11169793, 11379617]
private def bucket3 : List ℕ := [275987, 293507, 296243, 322243, 340819, 350003, 429907, 546643, 628499, 748387, 1003411, 1063123, 1248323, 1569619, 1667779, 1907107, 2346739, 2761571, 2765219, 4125427, 4638547, 5313523, 5318851, 5651011, 5757827, 6213491, 6325987, 6745523, 7403987, 7563443, 8062451, 8507651, 12284483]
private def bucket5 : List ℕ := [269141, 334661, 380197, 470389, 471061, 489941, 528709, 608581, 614437, 627733, 645077, 711397, 762373, 839429, 916613, 972197, 1260341, 1668053, 1780549, 1887749, 2118037, 2147909, 2307397, 2367397, 2477141, 2806373, 3141877, 3837013, 4174501, 4511989, 4849477, 5074469, 5140517, 5469749, 5798981, 6018469, 6086933, 6199429, 8468309, 8573221, 9202693, 9412517, 9727253, 10776373, 11720581, 12350053]
private def bucket7 : List ℕ := [300823, 333479, 343831, 376231, 471959, 489367, 533063, 618119, 699191, 723031, 977351, 1085719, 1195463, 1325911, 1396999, 1638583, 1859831, 2189063, 2473063, 2682887, 2847527, 2997623, 3732007, 3941831, 4722919, 5510903, 5622887, 6059623, 6718087, 6960199, 7589671, 7705783, 7815527, 8364247, 8428967, 8473991, 8533879, 9687911, 10632119, 10737031, 11051767, 12205799, 12625447, 12940183]
private def bucket9 : List ℕ := [283609, 391961, 434857, 504457, 553369, 578777, 659849, 669689, 889177, 903449, 1286569, 1496393, 1785337, 1864921, 2120473, 2228713, 2433721, 2438537, 2559449, 2748457, 3902489, 4146377, 4933849, 5158841, 5496329, 5946313, 6759241, 7527449, 8844377, 9019097, 10068217, 10907513, 11641897, 12481193]
private def bucket11 : List ℕ := [307147, 330859, 353963, 411371, 458123, 516283, 572251, 594523, 602891, 620507, 834859, 854171, 854587, 959083, 1115579, 1259563, 1454987, 1457051, 1607003, 1625867, 1771787, 1942139, 2189371, 2600603, 2918939, 3023851, 3457339, 4357307, 4934747, 5707259, 6044747, 6471163, 7091339, 7196251, 7239371, 7825723, 8227067, 8350283, 8885531, 9084667, 9609227, 10343611, 11182907, 11812379, 11917291]
private def bucket13 : List ℕ := [275981, 372013, 389533, 414269, 499277, 544813, 546781, 680189, 751997, 814829, 876013, 1076237, 1081229, 1181149, 1209181, 1538413, 1836797, 1873549, 2355037, 3509069, 4243453, 4680733, 5355709, 5918189, 6951293, 7170781, 7500013, 8101117, 8310941, 10304269, 10514093, 11248477, 12507421]
private def bucket15 : List ℕ := [282991, 298559, 314591, 332687, 366479, 400927, 453983, 462271, 479839, 640847, 683407, 722159, 1030847, 1134719, 1147759, 1276447, 1693103, 1795951, 2320511, 2630431, 2945167, 3469727, 3574639, 3766703, 3784463, 3879199, 5229151, 5346287, 5675519, 6004751, 6129119, 7117567, 7642127, 7747039, 7870399, 7980143, 8691247, 9320719, 10789487]

private def largeBucket (p : ℕ) : List ℕ :=
  match p % 16 with
  | 1 => bucket1 | 3 => bucket3 | 5 => bucket5 | 7 => bucket7
  | 9 => bucket9 | 11 => bucket11 | 13 => bucket13 | 15 => bucket15
  | _ => []
private theorem bucket1_prime : ∀ p ∈ bucket1, p.Prime := by
  intro p hp; simp only [bucket1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals primality (cert := .witnesses [
    .lucas {root := 3, primeFactors := [2, 11, 751]}, .lucas {root := 3, primeFactors := [2, 5, 13, 263]}, .lucas {root := 13, primeFactors := [2, 3, 263]}, .lucas {root := 2, primeFactors := [2, 3, 5, 67]},
    .lucas {root := 10, primeFactors := [2, 3, 4021]}, .lucas {root := 3, primeFactors := [2, 73, 349]}, .lucas {root := 6, primeFactors := [2, 5, 71, 73]}, .lucas {root := 20, primeFactors := [2, 3, 7, 19, 23]},
    .lucas {root := 13, primeFactors := [2, 3, 5, 983]}, .lucas {root := 19, primeFactors := [2, 3, 5, 113]}, .lucas {root := 2, primeFactors := [2, 3, 11, 59]}, .lucas {root := 3, primeFactors := [2, 7789]},
    .lucas {root := 5, primeFactors := [2, 3, 11, 41]}, .lucas {root := 3, primeFactors := [2, 127, 313]}, .lucas {root := 23, primeFactors := [2, 3, 5, 11, 17]}, .lucas {root := 2, primeFactors := [2, 13, 283]},
    .lucas {root := 11, primeFactors := [2, 3, 14717]}, .lucas {root := 17, primeFactors := [2, 5, 23]}, .lucas {root := 3, primeFactors := [2, 41, 1151]}, .lucas {root := 11, primeFactors := [2, 3, 5, 677]},
    .lucas {root := 2, primeFactors := [2, 3, 5, 43]}, .lucas {root := 10, primeFactors := [2, 3, 7, 1291]}, .lucas {root := 10, primeFactors := [2, 3, 19, 971]}, .lucas {root := 3, primeFactors := [2, 3, 13, 257]},
    .lucas {root := 5, primeFactors := [2, 3, 20047]}, .lucas {root := 3, primeFactors := [2, 3, 173]}, .lucas {root := 19, primeFactors := [2, 5, 1039]}, .lucas {root := 3, primeFactors := [2, 3, 10391]},
    .lucas {root := 3, primeFactors := [2, 62347]}, .lucas {root := 5, primeFactors := [2, 13, 47]}, .lucas {root := 7, primeFactors := [2, 3, 11, 1223]}, .lucas {root := 3, primeFactors := [2, 29, 61]},
    .lucas {root := 7, primeFactors := [2, 3, 14153]}, .lucas {root := 3, primeFactors := [2, 3, 5, 139]}, .lucas {root := 3, primeFactors := [2, 7, 12511]}, .lucas {root := 2, primeFactors := [2, 577]},
    .lucas {root := 3, primeFactors := [2, 47, 2309]}, .lucas {root := 3, primeFactors := [2, 167, 719]}, .lucas {root := 39, primeFactors := [2, 3, 5, 7, 71]}, .lucas {root := 6, primeFactors := [2, 3, 7, 31]},
    .lucas {root := 19, primeFactors := [2, 3, 5, 1303]}, .lucas {root := 11, primeFactors := [2, 3, 7, 37, 47]}, .lucas {root := 5, primeFactors := [2, 3, 113]}, .lucas {root := 5, primeFactors := [2, 3, 17, 2713]},
    .lucas {root := 7, primeFactors := [2, 3, 11, 151]}, .lucas {root := 2, primeFactors := [2, 3, 7, 103]}, .lucas {root := 7, primeFactors := [2, 3, 12979]}, .lucas {root := 2, primeFactors := [2, 3, 5, 281]},
    .lucas {root := 11, primeFactors := [2, 7, 50581]}, .lucas {root := 5, primeFactors := [2, 3, 7, 29, 643]}, .lucas {root := 3, primeFactors := [2, 5, 7, 157]}, .lucas {root := 5, primeFactors := [2, 3, 787]},
    .lucas {root := 17, primeFactors := [2, 3, 75553]}, .lucas {root := 3, primeFactors := [2, 29, 113, 139]}, .lucas {root := 19, primeFactors := [2, 19, 41]}, .lucas {root := 5, primeFactors := [2, 3, 103, 1559]},
    .lucas {root := 6, primeFactors := [2, 5, 13, 23, 331]}, .lucas {root := 3, primeFactors := [2, 3, 7, 103]}, .lucas {root := 3, primeFactors := [2, 4327]}, .lucas {root := 3, primeFactors := [2, 276929]},
    .lucas {root := 11, primeFactors := [2, 3, 5, 103]}, .lucas {root := 11, primeFactors := [2, 3, 185401]}, .lucas {root := 3, primeFactors := [2, 5, 467]}, .lucas {root := 7, primeFactors := [2, 3, 5, 37361]},
    .lucas {root := 2, primeFactors := [2, 3, 13, 19]}, .lucas {root := 3, primeFactors := [2, 5, 1483]}, .lucas {root := 2, primeFactors := [2, 953]}, .lucas {root := 5, primeFactors := [2, 3, 1907]},
    .lucas {root := 3, primeFactors := [2, 19, 34327]}, .lucas {root := 10, primeFactors := [2, 3, 101]}, .lucas {root := 2, primeFactors := [2, 19, 47]}, .lucas {root := 3, primeFactors := [2, 199, 1787]}])
private theorem bucket3_prime : ∀ p ∈ bucket3, p.Prime := by
  intro p hp; simp only [bucket3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals primality (cert := .witnesses [
    .lucas {root := 3, primeFactors := [2, 47, 367]}, .lucas {root := 2, primeFactors := [2, 137993]}, .lucas {root := 2, primeFactors := [2, 3, 11]}, .lucas {root := 2, primeFactors := [2, 101, 1453]},
    .lucas {root := 5, primeFactors := [2, 3, 11]}, .lucas {root := 2, primeFactors := [2, 17, 8713]}, .lucas {root := 7, primeFactors := [2, 3, 13]}, .lucas {root := 2, primeFactors := [2, 3, 43, 1249]},
    .lucas {root := 13, primeFactors := [2, 3, 5, 11]}, .lucas {root := 2, primeFactors := [2, 3, 43, 1321]}, .lucas {root := 2, primeFactors := [2, 17, 37]}, .lucas {root := 2, primeFactors := [2, 139, 1259]},
    .lucas {root := 2, primeFactors := [2, 3, 137, 523]}, .lucas {root := 2, primeFactors := [2, 3, 53, 191]}, .lucas {root := 7, primeFactors := [2, 3, 5, 7]}, .lucas {root := 6, primeFactors := [2, 13, 23, 1051]},
    .lucas {root := 2, primeFactors := [2, 13, 41]}, .lucas {root := 14, primeFactors := [2, 3, 13859]}, .lucas {root := 10, primeFactors := [2, 3, 929]}, .lucas {root := 2, primeFactors := [2, 3, 5, 11149]},
    .lucas {root := 2, primeFactors := [2, 5, 53]}, .lucas {root := 2, primeFactors := [2, 3, 167, 1061]}, .lucas {root := 2, primeFactors := [2, 59, 71, 149]}, .lucas {root := 3, primeFactors := [2, 7, 173]},
    .lucas {root := 3, primeFactors := [2, 3, 9689]}, .lucas {root := 5, primeFactors := [2, 19, 29]}, .lucas {root := 6, primeFactors := [2, 3, 1103]}, .lucas {root := 2, primeFactors := [2, 3, 7, 39709]},
    .lucas {root := 13, primeFactors := [2, 3, 17, 41]}, .lucas {root := 2, primeFactors := [2, 3, 19, 16729]}, .lucas {root := 5, primeFactors := [2, 11, 613]}, .lucas {root := 13, primeFactors := [2, 3, 29, 13487]},
    .lucas {root := 2, primeFactors := [2, 3, 5, 263]}, .lucas {root := 7, primeFactors := [2, 5, 7, 39451]}, .lucas {root := 2, primeFactors := [2, 3, 19, 379]}, .lucas {root := 3, primeFactors := [2, 86413]},
    .lucas {root := 2, primeFactors := [2, 1382609]}, .lucas {root := 3, primeFactors := [2, 3, 19, 163]}, .lucas {root := 2, primeFactors := [2, 3, 37, 18583]}, .lucas {root := 11, primeFactors := [2, 3, 11, 19, 137]},
    .lucas {root := 3, primeFactors := [2, 3, 853]}, .lucas {root := 2, primeFactors := [2, 3, 173, 5119]}, .lucas {root := 2, primeFactors := [2, 3, 5, 59, 601]}, .lucas {root := 3, primeFactors := [2, 53]},
    .lucas {root := 3, primeFactors := [2, 3, 5, 37, 1697]}, .lucas {root := 6, primeFactors := [2, 3, 13, 17]}, .lucas {root := 2, primeFactors := [2, 167, 17239]}, .lucas {root := 2, primeFactors := [2, 5, 29]},
    .lucas {root := 5, primeFactors := [2, 1451]}, .lucas {root := 5, primeFactors := [2, 2903]}, .lucas {root := 2, primeFactors := [2, 5, 107, 5807]}, .lucas {root := 2, primeFactors := [2, 19, 47]},
    .lucas {root := 6, primeFactors := [2, 5, 59, 1787]}, .lucas {root := 2, primeFactors := [2, 3, 1054331]}, .lucas {root := 3, primeFactors := [2, 3, 5, 101]}, .lucas {root := 2, primeFactors := [2, 7, 53, 9091]},
    .lucas {root := 2, primeFactors := [2, 113, 181]}, .lucas {root := 2, primeFactors := [2, 709]}, .lucas {root := 2, primeFactors := [2, 31, 43, 2837]}, .lucas {root := 6, primeFactors := [2, 5, 11, 107, 137]},
    .lucas {root := 11, primeFactors := [2, 3, 139]}, .lucas {root := 2, primeFactors := [2, 5, 17, 10009]}, .lucas {root := 5, primeFactors := [2, 7, 17, 19]}, .lucas {root := 5, primeFactors := [2, 97, 4523]},
    .lucas {root := 2, primeFactors := [2, 7, 877463]}])
private theorem bucket5_prime : ∀ p ∈ bucket5, p.Prime := by
  intro p hp; simp only [bucket5, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals primality (cert := .witnesses [
    .lucas {root := 3, primeFactors := [2, 29]}, .lucas {root := 2, primeFactors := [2, 5, 13457]}, .lucas {root := 2, primeFactors := [2, 5, 29, 577]}, .lucas {root := 2, primeFactors := [2, 3, 59, 179]},
    .lucas {root := 17, primeFactors := [2, 3, 47, 139]}, .lucas {root := 2, primeFactors := [2, 3, 39199]}, .lucas {root := 5, primeFactors := [2, 3, 109]}, .lucas {root := 2, primeFactors := [2, 3, 5, 2617]},
    .lucas {root := 2, primeFactors := [2, 5, 11, 17, 131]}, .lucas {root := 3, primeFactors := [2, 131]}, .lucas {root := 2, primeFactors := [2, 3, 7, 1049]}, .lucas {root := 2, primeFactors := [2, 3, 44059]},
    .lucas {root := 6, primeFactors := [2, 3, 5, 7, 23]}, .lucas {root := 3, primeFactors := [2, 5]}, .lucas {root := 2, primeFactors := [2, 25601]}, .lucas {root := 2, primeFactors := [2, 3, 51203]},
    .lucas {root := 2, primeFactors := [2, 3, 7, 47, 53]}, .lucas {root := 2, primeFactors := [2, 29, 67, 83]}, .lucas {root := 5, primeFactors := [2, 3, 7, 941]}, .lucas {root := 2, primeFactors := [2, 3, 13, 181]},
    .lucas {root := 5, primeFactors := [2, 3, 7, 13]}, .lucas {root := 5, primeFactors := [2, 3, 1093]}, .lucas {root := 2, primeFactors := [2, 209857]}, .lucas {root := 15, primeFactors := [2, 3, 7, 11, 31]},
    .lucas {root := 2, primeFactors := [2, 229153]}, .lucas {root := 3, primeFactors := [2, 17, 29]}, .lucas {root := 2, primeFactors := [2, 5, 29, 41, 53]}, .lucas {root := 7, primeFactors := [2, 5, 7, 37]},
    .lucas {root := 2, primeFactors := [2, 23, 18131]}, .lucas {root := 2, primeFactors := [2, 3, 7, 11, 41, 47]}, .lucas {root := 2, primeFactors := [2, 17, 23, 71]}, .lucas {root := 3, primeFactors := [2, 3, 71]},
    .lucas {root := 5, primeFactors := [2, 3, 23, 1279]}, .lucas {root := 2, primeFactors := [2, 3, 176503]}, .lucas {root := 14, primeFactors := [2, 5, 11, 17]}, .lucas {root := 2, primeFactors := [2, 7, 41, 1871]},
    .lucas {root := 5, primeFactors := [2, 3, 11]}, .lucas {root := 2, primeFactors := [2, 3, 7, 13, 2113]}, .lucas {root := 7, primeFactors := [2, 3, 5, 137]}, .lucas {root := 2, primeFactors := [2, 3, 65761]},
    .lucas {root := 2, primeFactors := [2, 5, 211, 587]}, .lucas {root := 5, primeFactors := [2, 3, 23, 31, 41]}, .lucas {root := 2, primeFactors := [2, 701593]}, .lucas {root := 6, primeFactors := [2, 3, 661]},
    .lucas {root := 3, primeFactors := [2, 3, 11, 3967]}, .lucas {root := 2, primeFactors := [2, 3, 261823]}, .lucas {root := 2, primeFactors := [2, 7, 601]}, .lucas {root := 2, primeFactors := [2, 3, 19, 16829]},
    .lucas {root := 2, primeFactors := [2, 3, 5, 11, 23]}, .lucas {root := 2, primeFactors := [2, 3, 13, 31, 311]}, .lucas {root := 2, primeFactors := [2, 5, 101]}, .lucas {root := 5, primeFactors := [2, 5051]},
    .lucas {root := 2, primeFactors := [2, 5, 10103]}, .lucas {root := 2, primeFactors := [2, 202061]}, .lucas {root := 5, primeFactors := [2, 3, 404123]}, .lucas {root := 10, primeFactors := [2, 3, 5, 11]},
    .lucas {root := 2, primeFactors := [2, 7, 61, 2971]}, .lucas {root := 2, primeFactors := [2, 7]}, .lucas {root := 7, primeFactors := [2, 3, 13, 1373]}, .lucas {root := 2, primeFactors := [2, 1285129]},
    .lucas {root := 2, primeFactors := [2, 29, 61, 773]}, .lucas {root := 3, primeFactors := [2, 5, 11, 43, 613]}, .lucas {root := 3, primeFactors := [2, 3, 19, 83]}, .lucas {root := 6, primeFactors := [2, 3, 53, 9463]},
    .lucas {root := 3, primeFactors := [2, 7, 101]}, .lucas {root := 2, primeFactors := [2, 269, 5657]}, .lucas {root := 3, primeFactors := [2, 3, 59]}, .lucas {root := 3, primeFactors := [2, 3, 1063]},
    .lucas {root := 6, primeFactors := [2, 3, 516619]}, .lucas {root := 5, primeFactors := [2, 3, 13, 41, 331]}, .lucas {root := 2, primeFactors := [2, 2117077]}, .lucas {root := 10, primeFactors := [2, 3, 7]},
    .lucas {root := 2, primeFactors := [2, 3, 5, 47629]}, .lucas {root := 13, primeFactors := [2, 3, 5, 71]}, .lucas {root := 2, primeFactors := [2, 3, 5, 8521]}, .lucas {root := 5, primeFactors := [2, 3, 766891]},
    .lucas {root := 5, primeFactors := [2, 3, 13, 419]}, .lucas {root := 17, primeFactors := [2, 3, 98047]}, .lucas {root := 2, primeFactors := [2, 2353129]}, .lucas {root := 5, primeFactors := [2, 3, 383]},
    .lucas {root := 2, primeFactors := [2, 23, 4597]}, .lucas {root := 7, primeFactors := [2, 3, 13]}, .lucas {root := 2, primeFactors := [2, 3, 719, 1249]}, .lucas {root := 3, primeFactors := [2, 3, 5, 31]},
    .lucas {root := 3, primeFactors := [2, 3, 7, 4651]}, .lucas {root := 2, primeFactors := [2, 3, 5, 195343]}, .lucas {root := 11, primeFactors := [2, 11, 109]}, .lucas {root := 2, primeFactors := [2, 3, 11, 13, 2399]}])
private theorem bucket7_prime : ∀ p ∈ bucket7, p.Prime := by
  intro p hp; simp only [bucket7, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals primality (cert := .witnesses [
    .lucas {root := 3, primeFactors := [2, 3, 181, 277]}, .lucas {root := 2, primeFactors := [2, 11, 13, 53]}, .lucas {root := 11, primeFactors := [2, 166739]}, .lucas {root := 3, primeFactors := [2, 3, 5, 73, 157]},
    .lucas {root := 14, primeFactors := [2, 3, 5, 11, 19]}, .lucas {root := 3, primeFactors := [2, 3, 5, 12541]}, .lucas {root := 2, primeFactors := [2, 3, 7]}, .lucas {root := 2, primeFactors := [2, 13, 2269]},
    .lucas {root := 2, primeFactors := [2, 117989]}, .lucas {root := 11, primeFactors := [2, 235979]}, .lucas {root := 5, primeFactors := [2, 3, 31, 877]}, .lucas {root := 14, primeFactors := [2, 3, 31]},
    .lucas {root := 5, primeFactors := [2, 179, 1489]}, .lucas {root := 7, primeFactors := [2, 3, 157]}, .lucas {root := 2, primeFactors := [2, 41, 3769]}, .lucas {root := 13, primeFactors := [2, 309059]},
    .lucas {root := 6, primeFactors := [2, 5, 241]}, .lucas {root := 11, primeFactors := [2, 5, 29, 2411]}, .lucas {root := 6, primeFactors := [2, 3, 5, 7, 11, 313]}, .lucas {root := 5, primeFactors := [2, 3, 37]},
    .lucas {root := 7, primeFactors := [2, 5, 11, 1777]}, .lucas {root := 2, primeFactors := [2, 3, 7, 73]}, .lucas {root := 3, primeFactors := [2, 3, 59, 3067]}, .lucas {root := 2, primeFactors := [2, 3, 727]},
    .lucas {root := 5, primeFactors := [2, 137, 4363]}, .lucas {root := 3, primeFactors := [2, 3, 5, 193, 229]}, .lucas {root := 2, primeFactors := [2, 3, 5, 13, 199]}, .lucas {root := 3, primeFactors := [2, 3, 77611]},
    .lucas {root := 5, primeFactors := [2, 3, 11, 37, 61]}, .lucas {root := 17, primeFactors := [2, 5, 7, 163]}, .lucas {root := 6, primeFactors := [2, 3, 7, 31]}, .lucas {root := 2, primeFactors := [2, 3, 7, 1303]},
    .lucas {root := 6, primeFactors := [2, 5, 109453]}, .lucas {root := 5, primeFactors := [2, 1094531]}, .lucas {root := 6, primeFactors := [2, 3, 29, 61, 233]}, .lucas {root := 2, primeFactors := [2, 3, 17, 19]},
    .lucas {root := 2, primeFactors := [2, 173, 3877]}, .lucas {root := 5, primeFactors := [2, 1341443]}, .lucas {root := 5, primeFactors := [2, 911]}, .lucas {root := 7, primeFactors := [2, 11, 71, 1823]},
    .lucas {root := 7, primeFactors := [2, 5, 211]}, .lucas {root := 2, primeFactors := [2, 5, 71, 2111]}, .lucas {root := 5, primeFactors := [2, 1498811]}, .lucas {root := 5, primeFactors := [2, 3, 661, 941]},
    .lucas {root := 11, primeFactors := [2, 5, 401, 983]}, .lucas {root := 7, primeFactors := [2, 3, 23, 31]}, .lucas {root := 11, primeFactors := [2, 3, 787153]}, .lucas {root := 2, primeFactors := [2, 3, 97]},
    .lucas {root := 5, primeFactors := [2, 263, 10477]}, .lucas {root := 2, primeFactors := [2, 3, 43, 641]}, .lucas {root := 5, primeFactors := [2, 17, 165379]}, .lucas {root := 3, primeFactors := [2, 17, 47, 79]},
    .lucas {root := 3, primeFactors := [2, 3, 1009937]}, .lucas {root := 3, primeFactors := [2, 3, 7]}, .lucas {root := 3, primeFactors := [2, 3, 47, 2647]}, .lucas {root := 7, primeFactors := [2, 7, 19, 89]},
    .lucas {root := 3, primeFactors := [2, 3, 7, 165719]}, .lucas {root := 15, primeFactors := [2, 3, 5, 11, 109, 211]}, .lucas {root := 2, primeFactors := [2, 3, 443]}, .lucas {root := 13, primeFactors := [2, 3, 7, 23, 2659]},
    .lucas {root := 5, primeFactors := [2, 73, 199, 269]}, .lucas {root := 3, primeFactors := [2, 3, 11, 41, 281]}, .lucas {root := 11, primeFactors := [2, 3, 7, 19]}, .lucas {root := 5, primeFactors := [2, 7, 13, 29, 1597]},
    .lucas {root := 3, primeFactors := [2, 5, 89]}, .lucas {root := 7, primeFactors := [2, 5, 7, 17, 7121]}, .lucas {root := 2, primeFactors := [2, 17, 709]}, .lucas {root := 7, primeFactors := [2, 3, 59, 24107]},
    .lucas {root := 2, primeFactors := [2, 3, 7, 607]}, .lucas {root := 7, primeFactors := [2, 5, 19, 50989]}, .lucas {root := 7, primeFactors := [2, 7, 23, 53, 89]}, .lucas {root := 7, primeFactors := [2, 3, 5, 17, 37, 569]},
    .lucas {root := 3, primeFactors := [2, 109]}, .lucas {root := 3, primeFactors := [2, 6977]}, .lucas {root := 3, primeFactors := [2, 3, 11, 55817]}, .lucas {root := 5, primeFactors := [2, 19, 29]},
    .lucas {root := 7, primeFactors := [2, 11, 503, 1103]}, .lucas {root := 3, primeFactors := [2, 5, 29, 907]}, .lucas {root := 3, primeFactors := [2, 3, 2104241]}, .lucas {root := 3, primeFactors := [2, 17, 881]},
    .lucas {root := 3, primeFactors := [2, 3, 239633]}])
private theorem bucket9_prime : ∀ p ∈ bucket9, p.Prime := by
  intro p hp; simp only [bucket9, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals primality (cert := .witnesses [
    .lucas {root := 11, primeFactors := [2, 3, 13, 101]}, .lucas {root := 3, primeFactors := [2, 5, 41, 239]}, .lucas {root := 2, primeFactors := [2, 7, 647]}, .lucas {root := 17, primeFactors := [2, 9059]},
    .lucas {root := 5, primeFactors := [2, 3, 18119]}, .lucas {root := 2, primeFactors := [2, 3, 31, 113]}, .lucas {root := 10, primeFactors := [2, 3, 21019]}, .lucas {root := 5, primeFactors := [2, 11, 131]},
    .lucas {root := 7, primeFactors := [2, 3, 23057]}, .lucas {root := 5, primeFactors := [2, 3, 137]}, .lucas {root := 3, primeFactors := [2, 11, 6577]}, .lucas {root := 5, primeFactors := [2, 43, 137]},
    .lucas {root := 3, primeFactors := [2, 7, 11783]}, .lucas {root := 3, primeFactors := [2, 97, 863]}, .lucas {root := 6, primeFactors := [2, 11, 421]}, .lucas {root := 5, primeFactors := [2, 3, 37049]},
    .lucas {root := 3, primeFactors := [2, 7, 13, 17, 73]}, .lucas {root := 26, primeFactors := [2, 3, 107, 167]}, .lucas {root := 3, primeFactors := [2, 103, 227]}, .lucas {root := 3, primeFactors := [2, 187049]},
    .lucas {root := 5, primeFactors := [2, 3, 7, 11, 23]}, .lucas {root := 13, primeFactors := [2, 3, 7, 10627]}, .lucas {root := 6, primeFactors := [2, 3, 5, 7, 37]}, .lucas {root := 19, primeFactors := [2, 3, 5, 15541]},
    .lucas {root := 5, primeFactors := [2, 3, 409]}, .lucas {root := 5, primeFactors := [2, 3, 9817]}, .lucas {root := 6, primeFactors := [2, 3, 7, 11, 67]}, .lucas {root := 5, primeFactors := [2, 3, 92863]},
    .lucas {root := 3, primeFactors := [2, 149]}, .lucas {root := 14, primeFactors := [2, 3, 5, 17, 1193]}, .lucas {root := 3, primeFactors := [2, 19, 61, 263]}, .lucas {root := 6, primeFactors := [2, 5, 13, 23, 107]},
    .lucas {root := 3, primeFactors := [2, 319931]}, .lucas {root := 5, primeFactors := [2, 3, 59, 647]}, .lucas {root := 6, primeFactors := [2, 3, 5, 271]}, .lucas {root := 2, primeFactors := [2, 5, 48781]},
    .lucas {root := 3, primeFactors := [2, 487811]}, .lucas {root := 3, primeFactors := [2, 3, 11, 151]}, .lucas {root := 2, primeFactors := [2, 9967]}, .lucas {root := 3, primeFactors := [2, 13, 39869]},
    .lucas {root := 3, primeFactors := [2, 3, 5, 41]}, .lucas {root := 11, primeFactors := [2, 3, 167, 1231]}, .lucas {root := 3, primeFactors := [2, 179]}, .lucas {root := 2, primeFactors := [2, 3, 5, 1433]},
    .lucas {root := 3, primeFactors := [2, 5, 128971]}, .lucas {root := 3, primeFactors := [2, 5, 19, 113]}, .lucas {root := 3, primeFactors := [2, 687041]}, .lucas {root := 5, primeFactors := [2, 3, 19, 53]},
    .lucas {root := 5, primeFactors := [2, 3, 41, 6043]}, .lucas {root := 17, primeFactors := [2, 3, 5, 23, 31, 79]}, .lucas {root := 2, primeFactors := [2, 5, 409]}, .lucas {root := 10, primeFactors := [2, 5, 23, 4091]},
    .lucas {root := 3, primeFactors := [2, 940931]}, .lucas {root := 2, primeFactors := [2, 13, 101, 421]}, .lucas {root := 3, primeFactors := [2, 1105547]}, .lucas {root := 2, primeFactors := [2, 5, 11, 47]},
    .lucas {root := 5, primeFactors := [2, 5171]}, .lucas {root := 3, primeFactors := [2, 109, 10343]}, .lucas {root := 2, primeFactors := [2, 31, 199]}, .lucas {root := 5, primeFactors := [2, 3, 17, 24677]},
    .lucas {root := 3, primeFactors := [2, 3, 13, 227]}, .lucas {root := 5, primeFactors := [2, 7, 11, 17707]}, .lucas {root := 5, primeFactors := [2, 3, 13, 37]}, .lucas {root := 2, primeFactors := [2, 2887]},
    .lucas {root := 2, primeFactors := [2, 11549]}, .lucas {root := 5, primeFactors := [2, 3, 7, 23099]}, .lucas {root := 2, primeFactors := [2, 3, 5, 67]}, .lucas {root := 2, primeFactors := [2, 97, 4021]},
    .lucas {root := 3, primeFactors := [2, 1560149]}])
private theorem bucket11_prime : ∀ p ∈ bucket11, p.Prime := by
  intro p hp; simp only [bucket11, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals primality (cert := .witnesses [
    .lucas {root := 2, primeFactors := [2, 3, 7, 71, 103]}, .lucas {root := 2, primeFactors := [2, 3, 11, 557]}, .lucas {root := 2, primeFactors := [2, 7, 131, 193]}, .lucas {root := 3, primeFactors := [2, 3, 13, 17]},
    .lucas {root := 2, primeFactors := [2, 5, 31, 1327]}, .lucas {root := 2, primeFactors := [2, 7, 43, 761]}, .lucas {root := 5, primeFactors := [2, 19, 29]}, .lucas {root := 2, primeFactors := [2, 3, 1103]},
    .lucas {root := 2, primeFactors := [2, 3, 13, 6619]}, .lucas {root := 11, primeFactors := [2, 3, 5, 7, 109]}, .lucas {root := 2, primeFactors := [2, 23, 359]}, .lucas {root := 2, primeFactors := [2, 3, 33029]},
    .lucas {root := 7, primeFactors := [2, 3, 157]}, .lucas {root := 2, primeFactors := [2, 5, 60289]}, .lucas {root := 2, primeFactors := [2, 461, 673]}, .lucas {root := 7, primeFactors := [2, 3, 5, 773]},
    .lucas {root := 2, primeFactors := [2, 3, 46381]}, .lucas {root := 2, primeFactors := [2, 5, 229, 373]}, .lucas {root := 2, primeFactors := [2, 3, 197, 241]}, .lucas {root := 2, primeFactors := [2, 3, 19, 47, 179]},
    .lucas {root := 6, primeFactors := [2, 5, 181]}, .lucas {root := 2, primeFactors := [2, 7, 11, 1811]}, .lucas {root := 2, primeFactors := [2, 557789]}, .lucas {root := 6, primeFactors := [2, 5, 61]},
    .lucas {root := 5, primeFactors := [2, 43, 2441]}, .lucas {root := 3, primeFactors := [2, 3, 209927]}, .lucas {root := 2, primeFactors := [2, 13, 107, 523]}, .lucas {root := 2, primeFactors := [2, 5, 7, 23, 181]},
    .lucas {root := 5, primeFactors := [2, 11, 73]}, .lucas {root := 3, primeFactors := [2, 5, 1607]}, .lucas {root := 2, primeFactors := [2, 803501]}, .lucas {root := 2, primeFactors := [2, 11, 263, 281]},
    .lucas {root := 2, primeFactors := [2, 5, 109]}, .lucas {root := 3, primeFactors := [2, 7, 29, 1091]}, .lucas {root := 2, primeFactors := [2, 885893]}, .lucas {root := 2, primeFactors := [2, 3, 19]},
    .lucas {root := 2, primeFactors := [2, 11, 43, 2053]}, .lucas {root := 2, primeFactors := [2, 3, 5, 19, 23, 167]}, .lucas {root := 5, primeFactors := [2, 3, 17]}, .lucas {root := 6, primeFactors := [2, 3, 3673]},
    .lucas {root := 2, primeFactors := [2, 59, 22039]}, .lucas {root := 6, primeFactors := [2, 3, 7, 13]}, .lucas {root := 2, primeFactors := [2, 11, 132679]}, .lucas {root := 2, primeFactors := [2, 5, 53]},
    .lucas {root := 2, primeFactors := [2, 3, 5, 19, 1061]}, .lucas {root := 3, primeFactors := [2, 3, 137, 701]}, .lucas {root := 7, primeFactors := [2, 3, 576223]}, .lucas {root := 2, primeFactors := [2, 7, 17, 23, 199]},
    .lucas {root := 2, primeFactors := [2, 2178653]}, .lucas {root := 19, primeFactors := [2, 5, 571]}, .lucas {root := 5, primeFactors := [2, 5711]}, .lucas {root := 5, primeFactors := [2, 3, 11423]},
    .lucas {root := 2, primeFactors := [2, 616843]}, .lucas {root := 2, primeFactors := [2, 2467373]}, .lucas {root := 2, primeFactors := [2, 3, 863]}, .lucas {root := 2, primeFactors := [2, 19, 29, 5179]},
    .lucas {root := 11, primeFactors := [2, 3, 23]}, .lucas {root := 5, primeFactors := [2, 3, 19, 1657]}, .lucas {root := 2, primeFactors := [2, 755593]}, .lucas {root := 2, primeFactors := [2, 3022373]},
    .lucas {root := 5, primeFactors := [2, 3, 13]}, .lucas {root := 6, primeFactors := [2, 3, 4993]}, .lucas {root := 2, primeFactors := [2, 3, 29959]}, .lucas {root := 3, primeFactors := [2, 3, 359509]},
    .lucas {root := 7, primeFactors := [2, 3, 7, 29, 41]}, .lucas {root := 2, primeFactors := [2, 71, 49939]}, .lucas {root := 10, primeFactors := [2, 3, 5, 19, 101]}, .lucas {root := 5, primeFactors := [2, 1103]},
    .lucas {root := 3, primeFactors := [2, 2207]}, .lucas {root := 2, primeFactors := [2, 5, 41, 17657]}, .lucas {root := 3, primeFactors := [2, 3, 5, 47]}, .lucas {root := 2, primeFactors := [2, 3, 37, 35251]},
    .lucas {root := 3, primeFactors := [2, 3, 71]}, .lucas {root := 2, primeFactors := [2, 3, 1279]}, .lucas {root := 2, primeFactors := [2, 67, 15349]}, .lucas {root := 2, primeFactors := [2, 4113533]},
    .lucas {root := 3, primeFactors := [2, 3, 5, 13]}, .lucas {root := 3, primeFactors := [2, 5, 107, 1951]}, .lucas {root := 2, primeFactors := [2, 4175141]}, .lucas {root := 3, primeFactors := [2, 3, 17, 281]},
    .lucas {root := 6, primeFactors := [2, 5, 31, 28663]}, .lucas {root := 3, primeFactors := [2, 431]}, .lucas {root := 2, primeFactors := [2, 3, 439, 3449]}, .lucas {root := 2, primeFactors := [2, 3, 5, 13]},
    .lucas {root := 2, primeFactors := [2, 11, 373, 1171]}, .lucas {root := 2, primeFactors := [2, 3, 5, 281, 409]}, .lucas {root := 5, primeFactors := [2, 3, 103]}, .lucas {root := 2, primeFactors := [2, 7, 17, 19, 2473]},
    .lucas {root := 2, primeFactors := [2, 809]}, .lucas {root := 7, primeFactors := [2, 3, 1619]}, .lucas {root := 2, primeFactors := [2, 19, 77713]}, .lucas {root := 2, primeFactors := [2, 5906189]},
    .lucas {root := 3, primeFactors := [2, 3, 5, 7, 11, 67]}])
private theorem bucket13_prime : ∀ p ∈ bucket13, p.Prime := by
  intro p hp; simp only [bucket13, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals primality (cert := .witnesses [
    .lucas {root := 3, primeFactors := [2, 431]}, .lucas {root := 2, primeFactors := [2, 3449]}, .lucas {root := 7, primeFactors := [2, 6899]}, .lucas {root := 2, primeFactors := [2, 5, 13799]},
    .lucas {root := 6, primeFactors := [2, 3, 89]}, .lucas {root := 5, primeFactors := [2, 3, 29, 1069]}, .lucas {root := 2, primeFactors := [2, 3, 11, 13, 227]}, .lucas {root := 7, primeFactors := [2, 3, 41, 421]},
    .lucas {root := 2, primeFactors := [2, 103567]}, .lucas {root := 2, primeFactors := [2, 3, 71, 293]}, .lucas {root := 2, primeFactors := [2, 124819]}, .lucas {root := 17, primeFactors := [2, 3, 83, 547]},
    .lucas {root := 6, primeFactors := [2, 3, 5, 13, 701]}, .lucas {root := 5, primeFactors := [2, 3, 47, 67]}, .lucas {root := 2, primeFactors := [2, 170047]}, .lucas {root := 2, primeFactors := [2, 7, 107, 251]},
    .lucas {root := 2, primeFactors := [2, 3, 5, 97]}, .lucas {root := 2, primeFactors := [2, 7, 29101]}, .lucas {root := 2, primeFactors := [2, 17, 29]}, .lucas {root := 2, primeFactors := [2, 3, 37, 1973]},
    .lucas {root := 2, primeFactors := [2, 7, 17, 19]}, .lucas {root := 2, primeFactors := [2, 7, 67]}, .lucas {root := 3, primeFactors := [2, 1877]}, .lucas {root := 3, primeFactors := [2, 3, 15017]},
    .lucas {root := 2, primeFactors := [2, 270307]}, .lucas {root := 2, primeFactors := [2, 13, 43]}, .lucas {root := 2, primeFactors := [2, 11, 2237]}, .lucas {root := 2, primeFactors := [2, 3, 98429]},
    .lucas {root := 7, primeFactors := [2, 719]}, .lucas {root := 7, primeFactors := [2, 1439]}, .lucas {root := 2, primeFactors := [2, 3, 5, 7, 2879]}, .lucas {root := 3, primeFactors := [2, 5, 641]},
    .lucas {root := 6, primeFactors := [2, 3, 128201]}, .lucas {root := 3, primeFactors := [2, 3, 7, 29]}, .lucas {root := 2, primeFactors := [2, 13, 35323]}, .lucas {root := 6, primeFactors := [2, 3, 71, 733]},
    .lucas {root := 2, primeFactors := [2, 3, 229, 857]}, .lucas {root := 12, primeFactors := [2, 3, 13, 23, 163]}, .lucas {root := 2, primeFactors := [2, 877267]}, .lucas {root := 3, primeFactors := [2, 5, 13, 17]},
    .lucas {root := 2, primeFactors := [2, 5, 17681]}, .lucas {root := 2, primeFactors := [2, 3, 353621]}, .lucas {root := 2, primeFactors := [2, 3, 7, 103, 541]}, .lucas {root := 3, primeFactors := [2, 7, 83]},
    .lucas {root := 10, primeFactors := [2, 3, 4649]}, .lucas {root := 2, primeFactors := [2, 111577]}, .lucas {root := 2, primeFactors := [2, 3, 446309]}, .lucas {root := 6, primeFactors := [2, 3, 761]},
    .lucas {root := 5, primeFactors := [2, 3, 9133]}, .lucas {root := 2, primeFactors := [2, 1479547]}, .lucas {root := 3, primeFactors := [2, 151]}, .lucas {root := 2, primeFactors := [2, 719, 2417]},
    .lucas {root := 2, primeFactors := [2, 7, 11, 97]}, .lucas {root := 3, primeFactors := [2, 14939]}, .lucas {root := 2, primeFactors := [2, 3, 5, 119513]}, .lucas {root := 5, primeFactors := [2, 3, 13, 131, 367]},
    .lucas {root := 2, primeFactors := [2, 3, 307, 733]}, .lucas {root := 10, primeFactors := [2, 3, 5, 17]}, .lucas {root := 3, primeFactors := [2, 5, 11, 37, 1021]}, .lucas {root := 3, primeFactors := [2, 5, 127]},
    .lucas {root := 2, primeFactors := [2, 3, 13, 5081]}, .lucas {root := 2, primeFactors := [2, 97, 797]}, .lucas {root := 2, primeFactors := [2, 17, 154619]}, .lucas {root := 3, primeFactors := [2, 3, 47, 277]},
    .lucas {root := 2, primeFactors := [2, 234343]}, .lucas {root := 2, primeFactors := [2, 3, 937373]}, .lucas {root := 3, primeFactors := [2, 71, 367]}, .lucas {root := 2, primeFactors := [2, 3, 5, 208457]}])
private theorem bucket15_prime : ∀ p ∈ bucket15, p.Prime := by
  intro p hp; simp only [bucket15, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals primality (cert := .witnesses [
    .lucas {root := 5, primeFactors := [2, 3, 131]}, .lucas {root := 6, primeFactors := [2, 3, 5, 9433]}, .lucas {root := 2, primeFactors := [2, 5, 7, 41]}, .lucas {root := 2, primeFactors := [2, 5741]},
    .lucas {root := 7, primeFactors := [2, 13, 11483]}, .lucas {root := 7, primeFactors := [2, 5, 163, 193]}, .lucas {root := 5, primeFactors := [2, 397, 419]}, .lucas {root := 3, primeFactors := [2, 409]},
    .lucas {root := 7, primeFactors := [2, 7, 26177]}, .lucas {root := 2, primeFactors := [2, 5, 13, 257]}, .lucas {root := 5, primeFactors := [2, 3, 66821]}, .lucas {root := 12, primeFactors := [2, 3, 13, 97]},
    .lucas {root := 7, primeFactors := [2, 5, 22699]}, .lucas {root := 5, primeFactors := [2, 226991]}, .lucas {root := 3, primeFactors := [2, 3, 5, 19, 811]}, .lucas {root := 10, primeFactors := [2, 3, 7, 17]},
    .lucas {root := 2, primeFactors := [2, 19993]}, .lucas {root := 6, primeFactors := [2, 3, 79973]}, .lucas {root := 7, primeFactors := [2, 3, 47]}, .lucas {root := 5, primeFactors := [2, 71, 4513]},
    .lucas {root := 5, primeFactors := [2, 41, 463]}, .lucas {root := 3, primeFactors := [2, 3, 37967]}, .lucas {root := 3, primeFactors := [2, 3, 5, 83]}, .lucas {root := 7, primeFactors := [2, 29, 12451]},
    .lucas {root := 3, primeFactors := [2, 3, 31, 163]}, .lucas {root := 5, primeFactors := [2, 17, 30319]}, .lucas {root := 5, primeFactors := [2, 7, 41]}, .lucas {root := 11, primeFactors := [2, 13, 19, 2297]},
    .lucas {root := 19, primeFactors := [2, 3, 233, 821]}, .lucas {root := 3, primeFactors := [2, 3, 229, 929]}, .lucas {root := 11, primeFactors := [2, 3, 7]}, .lucas {root := 5, primeFactors := [2, 839, 1009]},
    .lucas {root := 3, primeFactors := [2, 3, 5, 13, 307]}, .lucas {root := 3, primeFactors := [2, 3, 5, 7, 13, 17]}, .lucas {root := 7, primeFactors := [2, 5, 232051]}, .lucas {root := 3, primeFactors := [2, 83]},
    .lucas {root := 3, primeFactors := [2, 3, 5, 11, 2657]}, .lucas {root := 2, primeFactors := [2, 3, 13, 29, 31]}, .lucas {root := 3, primeFactors := [2, 3, 7, 70123]}, .lucas {root := 10, primeFactors := [2, 5, 17, 157]},
    .lucas {root := 5, primeFactors := [2, 13, 133451]}, .lucas {root := 7, primeFactors := [2, 3, 13]}, .lucas {root := 3, primeFactors := [2, 3, 53, 1249]}, .lucas {root := 3, primeFactors := [2, 5, 269]},
    .lucas {root := 13, primeFactors := [2, 5, 7, 5381]}, .lucas {root := 5, primeFactors := [2, 1883351]}, .lucas {root := 2, primeFactors := [2, 3, 5, 47, 61]}, .lucas {root := 5, primeFactors := [2, 11, 172021]},
    .lucas {root := 6, primeFactors := [2, 3, 41, 73]}, .lucas {root := 2, primeFactors := [2, 17959]}, .lucas {root := 3, primeFactors := [2, 3, 71837]}, .lucas {root := 3, primeFactors := [2, 3, 5, 71, 491]},
    .lucas {root := 5, primeFactors := [2, 11, 487, 499]}, .lucas {root := 5, primeFactors := [2, 3, 11]}, .lucas {root := 11, primeFactors := [2, 17, 79, 2113]}, .lucas {root := 2, primeFactors := [2, 3, 23, 29]},
    .lucas {root := 2, primeFactors := [2, 3, 4003]}, .lucas {root := 11, primeFactors := [2, 5, 24019]}, .lucas {root := 7, primeFactors := [2, 11, 13]}, .lucas {root := 3, primeFactors := [2, 3719]},
    .lucas {root := 17, primeFactors := [2, 103, 29753]}, .lucas {root := 3, primeFactors := [2, 857]}, .lucas {root := 3, primeFactors := [2, 3, 173, 6857]}, .lucas {root := 2, primeFactors := [2, 3, 139]},
    .lucas {root := 5, primeFactors := [2, 509, 7507]}, .lucas {root := 2, primeFactors := [2, 11, 47]}, .lucas {root := 3, primeFactors := [2, 2069]}, .lucas {root := 2, primeFactors := [2, 16553]},
    .lucas {root := 3, primeFactors := [2, 3, 13, 33107]}, .lucas {root := 2, primeFactors := [2, 3, 83, 439]}, .lucas {root := 3, primeFactors := [2, 3, 1311733]}, .lucas {root := 5, primeFactors := [2, 61, 149, 439]},
    .lucas {root := 6, primeFactors := [2, 3, 19, 43, 197]}, .lucas {root := 6, primeFactors := [2, 3, 5, 7]}, .lucas {root := 3, primeFactors := [2, 1471]}, .lucas {root := 3, primeFactors := [2, 3, 23537]},
    .lucas {root := 6, primeFactors := [2, 3, 11, 141223]}, .lucas {root := 2, primeFactors := [2, 3, 199]}, .lucas {root := 5, primeFactors := [2, 251, 21493]}])

private theorem largeBucket_prime {p : ℕ} (hp : p ∈ largeBucket p) : p.Prime := by
  unfold largeBucket at hp
  split at hp
  · exact bucket1_prime p hp
  · exact bucket3_prime p hp
  · exact bucket5_prime p hp
  · exact bucket7_prime p hp
  · exact bucket9_prime p hp
  · exact bucket11_prime p hp
  · exact bucket13_prime p hp
  · exact bucket15_prime p hp
  · simp at hp

private def checkPrime (p : ℕ) : Bool :=
  if Nat.ble p 250000 then isPrimeSqrtExec p else (largeBucket p).contains p

private theorem prime_of_checkPrime {p : ℕ} (h : checkPrime p = true) : p.Prime := by
  unfold checkPrime at h
  split at h
  · exact (isPrimeSqrtExec_eq_true_iff_prime p).mp h
  · exact largeBucket_prime (List.contains_iff_mem.mp h)

private def validSlice (E z q lo hi : ℕ) (T : Table) : Bool :=
  T.map Prod.fst == multipliersSlice E z q lo hi &&
    T.all fun (r, fs) => (fs.prod == E - q * r) && fs.all checkPrime

private def extractList (E z H q : ℕ) (T : Table) : List (ℕ × ℕ) :=
  T.flatMap fun (r, fs) => (fs.filter fun s =>
    Nat.blt z s && Nat.ble s H && !(E % s == 0) && Nat.blt H ((E - q * r) / s)).map (fun s => (r, s))

private theorem mem_extractList {E z H q r s : ℕ} {T : Table} :
    (r, s) ∈ extractList E z H q T ↔ ∃ fs, (r, fs) ∈ T ∧ s ∈ fs ∧
      z < s ∧ s ≤ H ∧ ¬s ∣ E ∧ H < (E - q * r) / s := by
  simp only [extractList, List.mem_flatMap, List.mem_map, List.mem_filter,
    Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, Nat.blt_eq, Nat.ble_eq,
    Nat.dvd_iff_mod_eq_zero, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, fs⟩, hrow, u, ⟨hmem, ⟨⟨⟨hz, hsH⟩, hnd⟩, hhk⟩⟩, rfl, rfl⟩
    exact ⟨fs, hrow, hmem, hz, hsH, hnd, hhk⟩
  · rintro ⟨fs, hrow, hmem, hz, hsH, hnd, hhk⟩
    exact ⟨(r, fs), hrow, s, ⟨hmem, ⟨⟨⟨hz, hsH⟩, hnd⟩, hhk⟩⟩, rfl, rfl⟩

private theorem prime_in_product {p : ℕ} (hp : p.Prime) (fs : List ℕ)
    (hpr : ∀ a ∈ fs, a.Prime) (hd : p ∣ fs.prod) : p ∈ fs := by
  induction fs with
  | nil => exact False.elim (hp.not_dvd_one hd)
  | cons a as ih =>
    rcases hp.dvd_mul.mp (show p ∣ a * as.prod from hd) with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (hpr a (by simp))).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun v hv => hpr v (List.mem_cons_of_mem a hv)) h))

private theorem slice_sub {E z H q lo hi : ℕ} {T : Table}
    (ok : validSlice E z q lo hi T = true) {r s : ℕ} :
    (r, s) ∈ extractList E z H q T ↔
      (lo ≤ r ∧ r < hi) ∧ (z < s ∧ s ≤ H) ∧ z < q ∧ r % 2 = 1 ∧
        s.Prime ∧ ¬s ∣ E ∧ s ∣ E - q * r ∧ H < (E - q * r) / s := by
  simp only [validSlice, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨keys, hproof⟩ := ok
  have certified {r' : ℕ} {fs : List ℕ} (h : (r', fs) ∈ T) :
      fs.prod = E - q * r' ∧ ∀ p ∈ fs, p.Prime := by
    obtain ⟨hm, hp⟩ := hproof (r', fs) h
    exact ⟨hm, fun p hmem => prime_of_checkPrime (hp p hmem)⟩
  rw [mem_extractList]
  constructor
  · rintro ⟨fs, hrow, hmem, hz, hsH, hnd, hhk⟩
    have hkey : r ∈ T.map Prod.fst := List.mem_map.mpr ⟨(r, fs), hrow, rfl⟩
    rw [keys, mem_multipliersSlice] at hkey
    obtain ⟨hlo, hhi, hq, hodd, _⟩ := hkey
    obtain ⟨hv, hall⟩ := certified hrow
    exact ⟨⟨hlo, hhi⟩, ⟨hz, hsH⟩, hq, hodd, hall s hmem, hnd, hv ▸ List.dvd_prod hmem, hhk⟩
  · rintro ⟨⟨hlo, hhi⟩, ⟨hz, hsH⟩, hq, hodd, hsp, hnd, hd, hhk⟩
    have hlt : q * r < E := by
      have hdiv := Nat.div_le_self (E - q * r) s
      have h1 : H < E - q * r := lt_of_lt_of_le hhk hdiv
      have hpos : 0 < E - q * r := lt_of_le_of_lt (Nat.zero_le H) h1
      exact Nat.lt_of_sub_pos hpos
    have hmem : r ∈ multipliersSlice E z q lo hi :=
      mem_multipliersSlice.mpr ⟨hlo, hhi, hq, hodd, hlt⟩
    rw [← keys, List.mem_map] at hmem
    obtain ⟨⟨_, fs⟩, hrow, rfl⟩ := hmem
    obtain ⟨hv, hall⟩ := certified hrow
    exact ⟨fs, hrow, prime_in_product hsp fs hall (hv ▸ hd), hz, hsH, hnd, hhk⟩

private def proposeSlice (q lo hi : ℕ) : Table :=
  (multipliersSlice 56000002 383 q lo hi).map fun r => (r, (56000002 - q * r).primeFactorsList)

private def table6557_0 : Table := eval% proposeSlice 6557 6558 6620
private def table6557_1 : Table := eval% proposeSlice 6557 6620 6682
private def table6557_2 : Table := eval% proposeSlice 6557 6682 6744
private def table6557_3 : Table := eval% proposeSlice 6557 6744 6806
private def table6557_4 : Table := eval% proposeSlice 6557 6806 6868
private def table6557_5 : Table := eval% proposeSlice 6557 6868 6930
private def table6557_6 : Table := eval% proposeSlice 6557 6930 6992
private def table6557_7 : Table := eval% proposeSlice 6557 6992 7054
private def table6557_8 : Table := eval% proposeSlice 6557 7054 7116
private def table6557_9 : Table := eval% proposeSlice 6557 7116 7178
private def table6557_10 : Table := eval% proposeSlice 6557 7178 7240
private def table6557_11 : Table := eval% proposeSlice 6557 7240 7302
private def table6557_12 : Table := eval% proposeSlice 6557 7302 7364
private def table6557_13 : Table := eval% proposeSlice 6557 7364 7426
private def table6557_14 : Table := eval% proposeSlice 6557 7426 7484
private theorem checked6557_0 : validSlice 56000002 383 6557 6558 6620 table6557_0 = true := rfl
private theorem checked6557_1 : validSlice 56000002 383 6557 6620 6682 table6557_1 = true := rfl
private theorem checked6557_2 : validSlice 56000002 383 6557 6682 6744 table6557_2 = true := rfl
private theorem checked6557_3 : validSlice 56000002 383 6557 6744 6806 table6557_3 = true := rfl
private theorem checked6557_4 : validSlice 56000002 383 6557 6806 6868 table6557_4 = true := rfl
private theorem checked6557_5 : validSlice 56000002 383 6557 6868 6930 table6557_5 = true := rfl
private theorem checked6557_6 : validSlice 56000002 383 6557 6930 6992 table6557_6 = true := rfl
private theorem checked6557_7 : validSlice 56000002 383 6557 6992 7054 table6557_7 = true := rfl
private theorem checked6557_8 : validSlice 56000002 383 6557 7054 7116 table6557_8 = true := rfl
private theorem checked6557_9 : validSlice 56000002 383 6557 7116 7178 table6557_9 = true := rfl
private theorem checked6557_10 : validSlice 56000002 383 6557 7178 7240 table6557_10 = true := rfl
private theorem checked6557_11 : validSlice 56000002 383 6557 7240 7302 table6557_11 = true := rfl
private theorem checked6557_12 : validSlice 56000002 383 6557 7302 7364 table6557_12 = true := rfl
private theorem checked6557_13 : validSlice 56000002 383 6557 7364 7426 table6557_13 = true := rfl
private theorem checked6557_14 : validSlice 56000002 383 6557 7426 7484 table6557_14 = true := rfl
private def list6557_0 : List (ℕ × ℕ) := [(6563, 1663), (6573, 523), (6573, 1451), (6577, 419), (6585, 1229), (6589, 1613), (6595, 547), (6601, 1571), (6601, 1619), (6603, 509), (6617, 409), (6617, 541)]
private theorem ext6557_0 : extractList 56000002 383 7483 6557 table6557_0 = list6557_0 := rfl
private def list6557_1 : List (ℕ × ℕ) := [(6625, 449), (6629, 757), (6631, 1193), (6643, 577), (6655, 1489), (6659, 853), (6659, 1607), (6663, 907), (6673, 431)]
private theorem ext6557_1 : extractList 56000002 383 7483 6557 table6557_1 = list6557_1 := rfl
private def list6557_2 : List (ℕ × ℕ) := [(6683, 1171), (6685, 1493), (6687, 461), (6687, 643), (6693, 727), (6693, 877), (6705, 659), (6707, 503), (6727, 701), (6741, 809)]
private theorem ext6557_2 : extractList 56000002 383 7483 6557 table6557_2 = list6557_2 := rfl
private def list6557_3 : List (ℕ × ℕ) := [(6745, 521), (6749, 1291), (6763, 439), (6783, 1019), (6791, 557), (6791, 1373), (6799, 677)]
private theorem ext6557_3 : extractList 56000002 383 7483 6557 table6557_3 = list6557_3 := rfl
private def list6557_4 : List (ℕ × ℕ) := [(6817, 467), (6827, 911), (6829, 821), (6849, 1109), (6857, 389), (6857, 1051), (6865, 401)]
private theorem ext6557_4 : extractList 56000002 383 7483 6557 table6557_4 = list6557_4 := rfl
private def list6557_5 : List (ℕ × ℕ) := [(6893, 1249), (6927, 941), (6929, 937)]
private theorem ext6557_5 : extractList 56000002 383 7483 6557 table6557_5 = list6557_5 := rfl
private def list6557_6 : List (ℕ × ℕ) := [(6931, 563), (6955, 709), (6967, 491), (6977, 1039)]
private theorem ext6557_6 : extractList 56000002 383 7483 6557 table6557_6 = list6557_6 := rfl
private def list6557_7 : List (ℕ × ℕ) := [(6993, 647), (7007, 953), (7013, 617), (7013, 773), (7023, 1307), (7045, 1069), (7047, 673), (7049, 823)]
private theorem ext6557_7 : extractList 56000002 383 7483 6557 table6557_7 = list6557_7 := rfl
private def list6557_8 : List (ℕ × ℕ) := [(7059, 1277), (7071, 1163)]
private theorem ext6557_8 : extractList 56000002 383 7483 6557 table6557_8 = list6557_8 := rfl
private def list6557_9 : List (ℕ × ℕ) := [(7127, 887), (7129, 599), (7141, 811), (7143, 691), (7149, 571)]
private theorem ext6557_9 : extractList 56000002 383 7483 6557 table6557_9 = list6557_9 := rfl
private def list6557_10 : List (ℕ × ℕ) := [(7201, 487), (7229, 859), (7231, 463)]
private theorem ext6557_10 : extractList 56000002 383 7483 6557 table6557_10 = list6557_10 := rfl
private def list6557_11 : List (ℕ × ℕ) := [(7241, 457), (7245, 619), (7259, 421), (7265, 443), (7275, 967), (7279, 433), (7293, 641), (7295, 397)]
private theorem ext6557_11 : extractList 56000002 383 7483 6557 table6557_11 = list6557_11 := rfl
private def list6557_12 : List (ℕ × ℕ) := [(7307, 1061), (7361, 929), (7363, 587)]
private theorem ext6557_12 : extractList 56000002 383 7483 6557 table6557_12 = list6557_12 := rfl
private def list6557_13 : List (ℕ × ℕ) := [(7373, 1013), (7379, 593), (7395, 743), (7395, 919), (7403, 769), (7407, 719), (7415, 419)]
private theorem ext6557_13 : extractList 56000002 383 7483 6557 table6557_13 = list6557_13 := rfl
private def list6557_14 : List (ℕ × ℕ) := [(7435, 409), (7435, 479), (7451, 569), (7469, 661), (7473, 883)]
private theorem ext6557_14 : extractList 56000002 383 7483 6557 table6557_14 = list6557_14 := rfl
private def raw6557 : List (ℕ × ℕ) := list6557_0 ++ list6557_1 ++ list6557_2 ++ list6557_3 ++ list6557_4 ++ list6557_5 ++ list6557_6 ++ list6557_7 ++ list6557_8 ++ list6557_9 ++ list6557_10 ++ list6557_11 ++ list6557_12 ++ list6557_13 ++ list6557_14
private def dedup6557 : List (ℕ × ℕ) := [(6563, 1663), (6573, 523), (6573, 1451), (6577, 419), (6585, 1229), (6589, 1613), (6595, 547), (6601, 1571), (6601, 1619), (6603, 509), (6617, 409), (6617, 541), (6625, 449), (6629, 757), (6631, 1193), (6643, 577), (6655, 1489), (6659, 853), (6659, 1607), (6663, 907), (6673, 431), (6683, 1171), (6685, 1493), (6687, 461), (6687, 643), (6693, 727), (6693, 877), (6705, 659), (6707, 503), (6727, 701), (6741, 809), (6745, 521), (6749, 1291), (6763, 439), (6783, 1019), (6791, 557), (6791, 1373), (6799, 677), (6817, 467), (6827, 911), (6829, 821), (6849, 1109), (6857, 389), (6857, 1051), (6865, 401), (6893, 1249), (6927, 941), (6929, 937), (6931, 563), (6955, 709), (6967, 491), (6977, 1039), (6993, 647), (7007, 953), (7013, 617), (7013, 773), (7023, 1307), (7045, 1069), (7047, 673), (7049, 823), (7059, 1277), (7071, 1163), (7127, 887), (7129, 599), (7141, 811), (7143, 691), (7149, 571), (7201, 487), (7229, 859), (7231, 463), (7241, 457), (7245, 619), (7259, 421), (7265, 443), (7275, 967), (7279, 433), (7293, 641), (7295, 397), (7307, 1061), (7361, 929), (7363, 587), (7373, 1013), (7379, 593), (7395, 743), (7395, 919), (7403, 769), (7407, 719), (7415, 419), (7435, 409), (7435, 479), (7451, 569), (7469, 661), (7473, 883)]

private def table6859_0 : Table := eval% proposeSlice 6859 6860 6923
private def table6859_1 : Table := eval% proposeSlice 6859 6923 6986
private def table6859_2 : Table := eval% proposeSlice 6859 6986 7049
private def table6859_3 : Table := eval% proposeSlice 6859 7049 7112
private def table6859_4 : Table := eval% proposeSlice 6859 7112 7175
private def table6859_5 : Table := eval% proposeSlice 6859 7175 7238
private def table6859_6 : Table := eval% proposeSlice 6859 7238 7301
private def table6859_7 : Table := eval% proposeSlice 6859 7301 7364
private def table6859_8 : Table := eval% proposeSlice 6859 7364 7427
private def table6859_9 : Table := eval% proposeSlice 6859 7427 7484
private theorem checked6859_0 : validSlice 56000002 383 6859 6860 6923 table6859_0 = true := rfl
private theorem checked6859_1 : validSlice 56000002 383 6859 6923 6986 table6859_1 = true := rfl
private theorem checked6859_2 : validSlice 56000002 383 6859 6986 7049 table6859_2 = true := rfl
private theorem checked6859_3 : validSlice 56000002 383 6859 7049 7112 table6859_3 = true := rfl
private theorem checked6859_4 : validSlice 56000002 383 6859 7112 7175 table6859_4 = true := rfl
private theorem checked6859_5 : validSlice 56000002 383 6859 7175 7238 table6859_5 = true := rfl
private theorem checked6859_6 : validSlice 56000002 383 6859 7238 7301 table6859_6 = true := rfl
private theorem checked6859_7 : validSlice 56000002 383 6859 7301 7364 table6859_7 = true := rfl
private theorem checked6859_8 : validSlice 56000002 383 6859 7364 7427 table6859_8 = true := rfl
private theorem checked6859_9 : validSlice 56000002 383 6859 7427 7484 table6859_9 = true := rfl
private def list6859_0 : List (ℕ × ℕ) := [(6877, 1163), (6889, 457), (6889, 709), (6895, 433), (6899, 809), (6903, 431), (6911, 907)]
private theorem ext6859_0 : extractList 56000002 383 7483 6859 table6859_0 = list6859_0 := rfl
private def list6859_1 : List (ℕ × ℕ) := [(6925, 1087), (6931, 557), (6933, 653), (6939, 619), (6941, 499), (6957, 509)]
private theorem ext6859_1 : extractList 56000002 383 7483 6859 table6859_1 = list6859_1 := rfl
private def list6859_2 : List (ℕ × ℕ) := [(6987, 631), (6997, 1063), (7035, 739), (7035, 953)]
private theorem ext6859_2 : extractList 56000002 383 7483 6859 table6859_2 = list6859_2 := rfl
private def list6859_3 : List (ℕ × ℕ) := [(7057, 601), (7059, 883), (7077, 673), (7089, 787), (7111, 727)]
private theorem ext6859_3 : extractList 56000002 383 7483 6859 table6859_3 = list6859_3 := rfl
private def list6859_4 : List (ℕ × ℕ) := [(7127, 443), (7153, 397), (7157, 677), (7171, 389), (7173, 587)]
private theorem ext6859_4 : extractList 56000002 383 7483 6859 table6859_4 = list6859_4 := rfl
private def list6859_5 : List (ℕ × ℕ) := [(7183, 467), (7197, 661), (7205, 563), (7219, 647)]
private theorem ext6859_5 : extractList 56000002 383 7483 6859 table6859_5 = list6859_5 := rfl
private def list6859_6 : List (ℕ × ℕ) := [(7249, 751), (7255, 421), (7255, 449), (7259, 761), (7279, 547), (7291, 439)]
private theorem ext6859_6 : extractList 56000002 383 7483 6859 table6859_6 = list6859_6 := rfl
private def list6859_7 : List (ℕ × ℕ) := [(7327, 523), (7327, 523), (7359, 733)]
private theorem ext6859_7 : extractList 56000002 383 7483 6859 table6859_7 = list6859_7 := rfl
private def list6859_8 : List (ℕ × ℕ) := [(7387, 571), (7417, 463)]
private theorem ext6859_8 : extractList 56000002 383 7483 6859 table6859_8 = list6859_8 := rfl
private def list6859_9 : List (ℕ × ℕ) := [(7457, 419), (7479, 503)]
private theorem ext6859_9 : extractList 56000002 383 7483 6859 table6859_9 = list6859_9 := rfl
private def raw6859 : List (ℕ × ℕ) := list6859_0 ++ list6859_1 ++ list6859_2 ++ list6859_3 ++ list6859_4 ++ list6859_5 ++ list6859_6 ++ list6859_7 ++ list6859_8 ++ list6859_9
private def dedup6859 : List (ℕ × ℕ) := [(6877, 1163), (6889, 457), (6889, 709), (6895, 433), (6899, 809), (6903, 431), (6911, 907), (6925, 1087), (6931, 557), (6933, 653), (6939, 619), (6941, 499), (6957, 509), (6987, 631), (6997, 1063), (7035, 739), (7035, 953), (7057, 601), (7059, 883), (7077, 673), (7089, 787), (7111, 727), (7127, 443), (7153, 397), (7157, 677), (7171, 389), (7173, 587), (7183, 467), (7197, 661), (7205, 563), (7219, 647), (7249, 751), (7255, 421), (7255, 449), (7259, 761), (7279, 547), (7291, 439), (7327, 523), (7359, 733), (7387, 571), (7417, 463), (7457, 419), (7479, 503)]

private def table7031_0 : Table := eval% proposeSlice 7031 7032 7097
private def table7031_1 : Table := eval% proposeSlice 7031 7097 7162
private def table7031_2 : Table := eval% proposeSlice 7031 7162 7227
private def table7031_3 : Table := eval% proposeSlice 7031 7227 7292
private def table7031_4 : Table := eval% proposeSlice 7031 7292 7357
private def table7031_5 : Table := eval% proposeSlice 7031 7357 7422
private def table7031_6 : Table := eval% proposeSlice 7031 7422 7484
private theorem checked7031_0 : validSlice 56000002 383 7031 7032 7097 table7031_0 = true := rfl
private theorem checked7031_1 : validSlice 56000002 383 7031 7097 7162 table7031_1 = true := rfl
private theorem checked7031_2 : validSlice 56000002 383 7031 7162 7227 table7031_2 = true := rfl
private theorem checked7031_3 : validSlice 56000002 383 7031 7227 7292 table7031_3 = true := rfl
private theorem checked7031_4 : validSlice 56000002 383 7031 7292 7357 table7031_4 = true := rfl
private theorem checked7031_5 : validSlice 56000002 383 7031 7357 7422 table7031_5 = true := rfl
private theorem checked7031_6 : validSlice 56000002 383 7031 7422 7484 table7031_6 = true := rfl
private def list7031_0 : List (ℕ × ℕ) := [(7049, 491), (7051, 401), (7051, 433), (7053, 397), (7063, 521), (7071, 673), (7079, 739)]
private theorem ext7031_0 : extractList 56000002 383 7483 7031 table7031_0 = list7031_0 := rfl
private def list7031_1 : List (ℕ × ℕ) := [(7113, 499), (7147, 449), (7155, 467)]
private theorem ext7031_1 : extractList 56000002 383 7483 7031 table7031_1 = list7031_1 := rfl
private def list7031_2 : List (ℕ × ℕ) := [(7173, 727), (7207, 419)]
private theorem ext7031_2 : extractList 56000002 383 7483 7031 table7031_2 = list7031_2 := rfl
private def list7031_3 : List (ℕ × ℕ) := []
private theorem ext7031_3 : extractList 56000002 383 7483 7031 table7031_3 = list7031_3 := rfl
private def list7031_4 : List (ℕ × ℕ) := []
private theorem ext7031_4 : extractList 56000002 383 7483 7031 table7031_4 = list7031_4 := rfl
private def list7031_5 : List (ℕ × ℕ) := [(7399, 463), (7405, 487)]
private theorem ext7031_5 : extractList 56000002 383 7483 7031 table7031_5 = list7031_5 := rfl
private def list7031_6 : List (ℕ × ℕ) := []
private theorem ext7031_6 : extractList 56000002 383 7483 7031 table7031_6 = list7031_6 := rfl
private def raw7031 : List (ℕ × ℕ) := list7031_0 ++ list7031_1 ++ list7031_2 ++ list7031_3 ++ list7031_4 ++ list7031_5 ++ list7031_6
private def dedup7031 : List (ℕ × ℕ) := [(7049, 491), (7051, 401), (7051, 433), (7053, 397), (7063, 521), (7071, 673), (7079, 739), (7113, 499), (7147, 449), (7155, 467), (7173, 727), (7207, 419), (7399, 463), (7405, 487)]

private def ltPair (a b : ℕ × ℕ) : Bool :=
  Nat.blt a.1 b.1 || (Nat.beq a.1 b.1 && Nat.blt a.2 b.2)

private theorem ltPair_trans {a b c : ℕ × ℕ} (h1 : ltPair a b = true) (h2 : ltPair b c = true) :
    ltPair a c = true := by
  simp only [ltPair, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h1 h2 ⊢
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · exact Or.inl (Nat.lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1 ▸ h2)
  · exact Or.inr ⟨e1.trans e2, Nat.lt_trans h1 h2⟩

private theorem ltPair_irrefl (a : ℕ × ℕ) : ltPair a a = false := by
  rw [ltPair, Bool.or_eq_false_iff, Bool.and_eq_false_iff]
  exact ⟨Bool.eq_false_iff.mpr (mt Nat.blt_eq.mp (Nat.lt_irrefl _)),
    Or.inr (Bool.eq_false_iff.mpr (mt Nat.blt_eq.mp (Nat.lt_irrefl _)))⟩

private def sortedPairs : List (ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | a :: b :: xs => ltPair a b && sortedPairs (b :: xs)

private theorem sortedPairs_head_lt {a : ℕ × ℕ} {xs : List (ℕ × ℕ)}
    (h : sortedPairs (a :: xs) = true) : ∀ b ∈ xs, ltPair a b = true := by
  induction xs generalizing a with
  | nil => intro b hb; simp at hb
  | cons c cs ih =>
    simp only [sortedPairs, Bool.and_eq_true] at h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact h.1
    · exact ltPair_trans h.1 (ih h.2 b hmem)

private theorem nodup_of_sortedPairs {l : List (ℕ × ℕ)} (h : sortedPairs l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    refine List.nodup_cons.mpr ⟨?_, ih ?_⟩
    · intro ha
      have hlt := sortedPairs_head_lt h a ha
      rw [ltPair_irrefl] at hlt
      exact Bool.false_ne_true hlt
    · cases xs with
      | nil => rfl
      | cons b bs => exact (Bool.and_eq_true _ _ |>.mp h).2

private def sortedNat : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: xs => Nat.blt a b && sortedNat (b :: xs)

private theorem sortedNat_append {a b : List ℕ} {x y : ℕ}
    (ha : sortedNat (a ++ [x]) = true) (hb : sortedNat (y :: b) = true) (hxy : x < y) :
    sortedNat ((a ++ [x]) ++ (y :: b)) = true := by
  induction a with
  | nil =>
    simp only [List.nil_append, List.singleton_append, sortedNat, Bool.and_eq_true, Nat.blt_eq]
    exact ⟨hxy, hb⟩
  | cons z zs ih =>
    cases zs with
    | nil =>
      simp only [List.cons_append, List.nil_append, sortedNat, Bool.and_eq_true, Nat.blt_eq] at ha ⊢
      exact ⟨ha.1, hxy, hb⟩
    | cons w ws =>
      simp only [List.cons_append, sortedNat, Bool.and_eq_true] at ha ⊢
      exact ⟨ha.1, ih ha.2⟩

private theorem sortedNat_head_lt {a : ℕ} {xs : List ℕ}
    (h : sortedNat (a :: xs) = true) : ∀ b ∈ xs, a < b := by
  induction xs generalizing a with
  | nil => intro b hb; simp at hb
  | cons c cs ih =>
    simp only [sortedNat, Bool.and_eq_true, Nat.blt_eq] at h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact h.1
    · exact Nat.lt_trans h.1 (ih h.2 b hmem)

private theorem nodup_of_sortedNat {l : List ℕ} (h : sortedNat l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    refine List.nodup_cons.mpr ⟨?_, ih ?_⟩
    · intro ha
      exact Nat.lt_irrefl a (sortedNat_head_lt h a ha)
    · cases xs with
      | nil => rfl
      | cons b bs => exact (Bool.and_eq_true _ _ |>.mp h).2

private theorem toFinset_eq_of_cover {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α]
    {a b : List α} (h1 : a.all (fun x => b.contains x) = true)
    (h2 : b.all (fun x => a.contains x) = true) : a.toFinset = b.toFinset := by
  ext x
  simp only [List.mem_toFinset]
  constructor
  · intro hx; exact List.contains_iff_mem.mp (List.all_eq_true.mp h1 x hx)
  · intro hx; exact List.contains_iff_mem.mp (List.all_eq_true.mp h2 x hx)

private theorem dedup6557_sorted : sortedPairs dedup6557 = true := rfl
private theorem raw6557_sub : raw6557.all (fun x => dedup6557.contains x) = true := rfl
private theorem dedup6557_sub : dedup6557.all (fun x => raw6557.contains x) = true := rfl
private theorem placements_6557_eq : placements 56000002 383 7483 6557 = dedup6557.toFinset := by
  rw [← toFinset_eq_of_cover raw6557_sub dedup6557_sub]; ext ⟨r, s⟩
  rw [mem_placements, List.mem_toFinset]
  simp only [raw6557, List.mem_append, ← ext6557_0, ← ext6557_1, ← ext6557_2, ← ext6557_3, ← ext6557_4, ← ext6557_5, ← ext6557_6, ← ext6557_7, ← ext6557_8, ← ext6557_9, ← ext6557_10, ← ext6557_11, ← ext6557_12, ← ext6557_13, ← ext6557_14]
  have h0 := slice_sub (H := 7483) checked6557_0 (r := r) (s := s)
  have h1 := slice_sub (H := 7483) checked6557_1 (r := r) (s := s)
  have h2 := slice_sub (H := 7483) checked6557_2 (r := r) (s := s)
  have h3 := slice_sub (H := 7483) checked6557_3 (r := r) (s := s)
  have h4 := slice_sub (H := 7483) checked6557_4 (r := r) (s := s)
  have h5 := slice_sub (H := 7483) checked6557_5 (r := r) (s := s)
  have h6 := slice_sub (H := 7483) checked6557_6 (r := r) (s := s)
  have h7 := slice_sub (H := 7483) checked6557_7 (r := r) (s := s)
  have h8 := slice_sub (H := 7483) checked6557_8 (r := r) (s := s)
  have h9 := slice_sub (H := 7483) checked6557_9 (r := r) (s := s)
  have h10 := slice_sub (H := 7483) checked6557_10 (r := r) (s := s)
  have h11 := slice_sub (H := 7483) checked6557_11 (r := r) (s := s)
  have h12 := slice_sub (H := 7483) checked6557_12 (r := r) (s := s)
  have h13 := slice_sub (H := 7483) checked6557_13 (r := r) (s := s)
  have h14 := slice_sub (H := 7483) checked6557_14 (r := r) (s := s)
  constructor
  · rintro ⟨⟨hr, hrH⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩
    by_cases hc0 : r < 6620
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0.mpr ⟨⟨hr, hc0⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩))))))))))))))
    by_cases hc1 : r < 6682
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1.mpr ⟨⟨le_of_not_gt hc0, hc1⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩))))))))))))))
    by_cases hc2 : r < 6744
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h2.mpr ⟨⟨le_of_not_gt hc1, hc2⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩)))))))))))))
    by_cases hc3 : r < 6806
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h3.mpr ⟨⟨le_of_not_gt hc2, hc3⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩))))))))))))
    by_cases hc4 : r < 6868
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h4.mpr ⟨⟨le_of_not_gt hc3, hc4⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩)))))))))))
    by_cases hc5 : r < 6930
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h5.mpr ⟨⟨le_of_not_gt hc4, hc5⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩))))))))))
    by_cases hc6 : r < 6992
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h6.mpr ⟨⟨le_of_not_gt hc5, hc6⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩)))))))))
    by_cases hc7 : r < 7054
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h7.mpr ⟨⟨le_of_not_gt hc6, hc7⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩))))))))
    by_cases hc8 : r < 7116
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h8.mpr ⟨⟨le_of_not_gt hc7, hc8⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩)))))))
    by_cases hc9 : r < 7178
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h9.mpr ⟨⟨le_of_not_gt hc8, hc9⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩))))))
    by_cases hc10 : r < 7240
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h10.mpr ⟨⟨le_of_not_gt hc9, hc10⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩)))))
    by_cases hc11 : r < 7302
    · exact Or.inl (Or.inl (Or.inl (Or.inr (h11.mpr ⟨⟨le_of_not_gt hc10, hc11⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩))))
    by_cases hc12 : r < 7364
    · exact Or.inl (Or.inl (Or.inr (h12.mpr ⟨⟨le_of_not_gt hc11, hc12⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩)))
    by_cases hc13 : r < 7426
    · exact Or.inl (Or.inr (h13.mpr ⟨⟨le_of_not_gt hc12, hc13⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩))
    · exact Or.inr (h14.mpr ⟨⟨le_of_not_gt hc13, Nat.lt_succ_of_le hrH⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩)
  · intro hm; rcases hm with ((((((((((((((h0' | h1') | h2') | h3') | h4') | h5') | h6') | h7') | h8') | h9') | h10') | h11') | h12') | h13') | h14')
    · obtain ⟨⟨hlo, hhi⟩, rest⟩ := h0.mp h0'; exact ⟨⟨hlo, Nat.le_of_lt_succ (lt_of_lt_of_le hhi (by norm_num))⟩, rest⟩
    · obtain ⟨⟨hlo, hhi⟩, rest⟩ := h1.mp h1'; exact ⟨⟨lt_of_lt_of_le (by norm_num) hlo, Nat.le_of_lt_succ (lt_of_lt_of_le hhi (by norm_num))⟩, rest⟩
    · obtain ⟨⟨hlo, hhi⟩, rest⟩ := h2.mp h2'; exact ⟨⟨lt_of_lt_of_le (by norm_num) hlo, Nat.le_of_lt_succ (lt_of_lt_of_le hhi (by norm_num))⟩, rest⟩
    · obtain ⟨⟨hlo, hhi⟩, rest⟩ := h3.mp h3'; exact ⟨⟨lt_of_lt_of_le (by norm_num) hlo, Nat.le_of_lt_succ (lt_of_lt_of_le hhi (by norm_num))⟩, rest⟩
    · obtain ⟨⟨hlo, hhi⟩, rest⟩ := h4.mp h4'; exact ⟨⟨lt_of_lt_of_le (by norm_num) hlo, Nat.le_of_lt_succ (lt_of_lt_of_le hhi (by norm_num))⟩, rest⟩
    · obtain ⟨⟨hlo, hhi⟩, rest⟩ := h5.mp h5'; exact ⟨⟨lt_of_lt_of_le (by norm_num) hlo, Nat.le_of_lt_succ (lt_of_lt_of_le hhi (by norm_num))⟩, rest⟩
    · obtain ⟨⟨hlo, hhi⟩, rest⟩ := h6.mp h6'; exact ⟨⟨lt_of_lt_of_le (by norm_num) hlo, Nat.le_of_lt_succ (lt_of_lt_of_le hhi (by norm_num))⟩, rest⟩
    · obtain ⟨⟨hlo, hhi⟩, rest⟩ := h7.mp h7'; exact ⟨⟨lt_of_lt_of_le (by norm_num) hlo, Nat.le_of_lt_succ (lt_of_lt_of_le hhi (by norm_num))⟩, rest⟩
    · obtain ⟨⟨hlo, hhi⟩, rest⟩ := h8.mp h8'; exact ⟨⟨lt_of_lt_of_le (by norm_num) hlo, Nat.le_of_lt_succ (lt_of_lt_of_le hhi (by norm_num))⟩, rest⟩
    · obtain ⟨⟨hlo, hhi⟩, rest⟩ := h9.mp h9'; exact ⟨⟨lt_of_lt_of_le (by norm_num) hlo, Nat.le_of_lt_succ (lt_of_lt_of_le hhi (by norm_num))⟩, rest⟩
    · obtain ⟨⟨hlo, hhi⟩, rest⟩ := h10.mp h10'; exact ⟨⟨lt_of_lt_of_le (by norm_num) hlo, Nat.le_of_lt_succ (lt_of_lt_of_le hhi (by norm_num))⟩, rest⟩
    · obtain ⟨⟨hlo, hhi⟩, rest⟩ := h11.mp h11'; exact ⟨⟨lt_of_lt_of_le (by norm_num) hlo, Nat.le_of_lt_succ (lt_of_lt_of_le hhi (by norm_num))⟩, rest⟩
    · obtain ⟨⟨hlo, hhi⟩, rest⟩ := h12.mp h12'; exact ⟨⟨lt_of_lt_of_le (by norm_num) hlo, Nat.le_of_lt_succ (lt_of_lt_of_le hhi (by norm_num))⟩, rest⟩
    · obtain ⟨⟨hlo, hhi⟩, rest⟩ := h13.mp h13'; exact ⟨⟨lt_of_lt_of_le (by norm_num) hlo, Nat.le_of_lt_succ (lt_of_lt_of_le hhi (by norm_num))⟩, rest⟩
    · obtain ⟨⟨hlo, hhi⟩, rest⟩ := h14.mp h14'; exact ⟨⟨lt_of_lt_of_le (by norm_num) hlo, Nat.le_of_lt_succ (lt_of_lt_of_le hhi (by norm_num))⟩, rest⟩

private theorem dedup6859_sorted : sortedPairs dedup6859 = true := rfl
private theorem raw6859_sub : raw6859.all (fun x => dedup6859.contains x) = true := rfl
private theorem dedup6859_sub : dedup6859.all (fun x => raw6859.contains x) = true := rfl
private theorem placements_6859_eq : placements 56000002 383 7483 6859 = dedup6859.toFinset := by
  rw [← toFinset_eq_of_cover raw6859_sub dedup6859_sub]; ext ⟨r, s⟩
  rw [mem_placements, List.mem_toFinset]
  simp only [raw6859, List.mem_append, ← ext6859_0, ← ext6859_1, ← ext6859_2, ← ext6859_3, ← ext6859_4, ← ext6859_5, ← ext6859_6, ← ext6859_7, ← ext6859_8, ← ext6859_9]
  have h0 := slice_sub (H := 7483) checked6859_0 (r := r) (s := s)
  have h1 := slice_sub (H := 7483) checked6859_1 (r := r) (s := s)
  have h2 := slice_sub (H := 7483) checked6859_2 (r := r) (s := s)
  have h3 := slice_sub (H := 7483) checked6859_3 (r := r) (s := s)
  have h4 := slice_sub (H := 7483) checked6859_4 (r := r) (s := s)
  have h5 := slice_sub (H := 7483) checked6859_5 (r := r) (s := s)
  have h6 := slice_sub (H := 7483) checked6859_6 (r := r) (s := s)
  have h7 := slice_sub (H := 7483) checked6859_7 (r := r) (s := s)
  have h8 := slice_sub (H := 7483) checked6859_8 (r := r) (s := s)
  have h9 := slice_sub (H := 7483) checked6859_9 (r := r) (s := s)
  constructor
  · rintro ⟨⟨hr, hrH⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩
    by_cases hc0 : r < 6923
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0.mpr ⟨⟨hr, hc0⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩)))))))))
    by_cases hc1 : r < 6986
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1.mpr ⟨⟨le_of_not_gt hc0, hc1⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩)))))))))
    by_cases hc2 : r < 7049
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h2.mpr ⟨⟨le_of_not_gt hc1, hc2⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩))))))))
    by_cases hc3 : r < 7112
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h3.mpr ⟨⟨le_of_not_gt hc2, hc3⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩)))))))
    by_cases hc4 : r < 7175
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h4.mpr ⟨⟨le_of_not_gt hc3, hc4⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩))))))
    by_cases hc5 : r < 7238
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h5.mpr ⟨⟨le_of_not_gt hc4, hc5⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩)))))
    by_cases hc6 : r < 7301
    · exact Or.inl (Or.inl (Or.inl (Or.inr (h6.mpr ⟨⟨le_of_not_gt hc5, hc6⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩))))
    by_cases hc7 : r < 7364
    · exact Or.inl (Or.inl (Or.inr (h7.mpr ⟨⟨le_of_not_gt hc6, hc7⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩)))
    by_cases hc8 : r < 7427
    · exact Or.inl (Or.inr (h8.mpr ⟨⟨le_of_not_gt hc7, hc8⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩))
    · exact Or.inr (h9.mpr ⟨⟨le_of_not_gt hc8, Nat.lt_succ_of_le hrH⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩)
  · intro hm; rcases hm with (((((((((h0' | h1') | h2') | h3') | h4') | h5') | h6') | h7') | h8') | h9')
    · obtain ⟨⟨hlo, hhi⟩, rest⟩ := h0.mp h0'; exact ⟨⟨hlo, Nat.le_of_lt_succ (lt_of_lt_of_le hhi (by norm_num))⟩, rest⟩
    · obtain ⟨⟨hlo, hhi⟩, rest⟩ := h1.mp h1'; exact ⟨⟨lt_of_lt_of_le (by norm_num) hlo, Nat.le_of_lt_succ (lt_of_lt_of_le hhi (by norm_num))⟩, rest⟩
    · obtain ⟨⟨hlo, hhi⟩, rest⟩ := h2.mp h2'; exact ⟨⟨lt_of_lt_of_le (by norm_num) hlo, Nat.le_of_lt_succ (lt_of_lt_of_le hhi (by norm_num))⟩, rest⟩
    · obtain ⟨⟨hlo, hhi⟩, rest⟩ := h3.mp h3'; exact ⟨⟨lt_of_lt_of_le (by norm_num) hlo, Nat.le_of_lt_succ (lt_of_lt_of_le hhi (by norm_num))⟩, rest⟩
    · obtain ⟨⟨hlo, hhi⟩, rest⟩ := h4.mp h4'; exact ⟨⟨lt_of_lt_of_le (by norm_num) hlo, Nat.le_of_lt_succ (lt_of_lt_of_le hhi (by norm_num))⟩, rest⟩
    · obtain ⟨⟨hlo, hhi⟩, rest⟩ := h5.mp h5'; exact ⟨⟨lt_of_lt_of_le (by norm_num) hlo, Nat.le_of_lt_succ (lt_of_lt_of_le hhi (by norm_num))⟩, rest⟩
    · obtain ⟨⟨hlo, hhi⟩, rest⟩ := h6.mp h6'; exact ⟨⟨lt_of_lt_of_le (by norm_num) hlo, Nat.le_of_lt_succ (lt_of_lt_of_le hhi (by norm_num))⟩, rest⟩
    · obtain ⟨⟨hlo, hhi⟩, rest⟩ := h7.mp h7'; exact ⟨⟨lt_of_lt_of_le (by norm_num) hlo, Nat.le_of_lt_succ (lt_of_lt_of_le hhi (by norm_num))⟩, rest⟩
    · obtain ⟨⟨hlo, hhi⟩, rest⟩ := h8.mp h8'; exact ⟨⟨lt_of_lt_of_le (by norm_num) hlo, Nat.le_of_lt_succ (lt_of_lt_of_le hhi (by norm_num))⟩, rest⟩
    · obtain ⟨⟨hlo, hhi⟩, rest⟩ := h9.mp h9'; exact ⟨⟨lt_of_lt_of_le (by norm_num) hlo, Nat.le_of_lt_succ (lt_of_lt_of_le hhi (by norm_num))⟩, rest⟩

private theorem dedup7031_sorted : sortedPairs dedup7031 = true := rfl
private theorem raw7031_sub : raw7031.all (fun x => dedup7031.contains x) = true := rfl
private theorem dedup7031_sub : dedup7031.all (fun x => raw7031.contains x) = true := rfl
private theorem placements_7031_eq : placements 56000002 383 7483 7031 = dedup7031.toFinset := by
  rw [← toFinset_eq_of_cover raw7031_sub dedup7031_sub]; ext ⟨r, s⟩
  rw [mem_placements, List.mem_toFinset]
  simp only [raw7031, List.mem_append, ← ext7031_0, ← ext7031_1, ← ext7031_2, ← ext7031_3, ← ext7031_4, ← ext7031_5, ← ext7031_6]
  have h0 := slice_sub (H := 7483) checked7031_0 (r := r) (s := s)
  have h1 := slice_sub (H := 7483) checked7031_1 (r := r) (s := s)
  have h2 := slice_sub (H := 7483) checked7031_2 (r := r) (s := s)
  have h3 := slice_sub (H := 7483) checked7031_3 (r := r) (s := s)
  have h4 := slice_sub (H := 7483) checked7031_4 (r := r) (s := s)
  have h5 := slice_sub (H := 7483) checked7031_5 (r := r) (s := s)
  have h6 := slice_sub (H := 7483) checked7031_6 (r := r) (s := s)
  constructor
  · rintro ⟨⟨hr, hrH⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩
    by_cases hc0 : r < 7097
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0.mpr ⟨⟨hr, hc0⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩))))))
    by_cases hc1 : r < 7162
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1.mpr ⟨⟨le_of_not_gt hc0, hc1⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩))))))
    by_cases hc2 : r < 7227
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h2.mpr ⟨⟨le_of_not_gt hc1, hc2⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩)))))
    by_cases hc3 : r < 7292
    · exact Or.inl (Or.inl (Or.inl (Or.inr (h3.mpr ⟨⟨le_of_not_gt hc2, hc3⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩))))
    by_cases hc4 : r < 7357
    · exact Or.inl (Or.inl (Or.inr (h4.mpr ⟨⟨le_of_not_gt hc3, hc4⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩)))
    by_cases hc5 : r < 7422
    · exact Or.inl (Or.inr (h5.mpr ⟨⟨le_of_not_gt hc4, hc5⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩))
    · exact Or.inr (h6.mpr ⟨⟨le_of_not_gt hc5, Nat.lt_succ_of_le hrH⟩, hsB, hq, hodd, hsp, hnd, hd, hhk⟩)
  · intro hm; rcases hm with ((((((h0' | h1') | h2') | h3') | h4') | h5') | h6')
    · obtain ⟨⟨hlo, hhi⟩, rest⟩ := h0.mp h0'; exact ⟨⟨hlo, Nat.le_of_lt_succ (lt_of_lt_of_le hhi (by norm_num))⟩, rest⟩
    · obtain ⟨⟨hlo, hhi⟩, rest⟩ := h1.mp h1'; exact ⟨⟨lt_of_lt_of_le (by norm_num) hlo, Nat.le_of_lt_succ (lt_of_lt_of_le hhi (by norm_num))⟩, rest⟩
    · obtain ⟨⟨hlo, hhi⟩, rest⟩ := h2.mp h2'; exact ⟨⟨lt_of_lt_of_le (by norm_num) hlo, Nat.le_of_lt_succ (lt_of_lt_of_le hhi (by norm_num))⟩, rest⟩
    · obtain ⟨⟨hlo, hhi⟩, rest⟩ := h3.mp h3'; exact ⟨⟨lt_of_lt_of_le (by norm_num) hlo, Nat.le_of_lt_succ (lt_of_lt_of_le hhi (by norm_num))⟩, rest⟩
    · obtain ⟨⟨hlo, hhi⟩, rest⟩ := h4.mp h4'; exact ⟨⟨lt_of_lt_of_le (by norm_num) hlo, Nat.le_of_lt_succ (lt_of_lt_of_le hhi (by norm_num))⟩, rest⟩
    · obtain ⟨⟨hlo, hhi⟩, rest⟩ := h5.mp h5'; exact ⟨⟨lt_of_lt_of_le (by norm_num) hlo, Nat.le_of_lt_succ (lt_of_lt_of_le hhi (by norm_num))⟩, rest⟩
    · obtain ⟨⟨hlo, hhi⟩, rest⟩ := h6.mp h6'; exact ⟨⟨lt_of_lt_of_le (by norm_num) hlo, Nat.le_of_lt_succ (lt_of_lt_of_le hhi (by norm_num))⟩, rest⟩

private def foldedDedup0 : List ℕ := [3935447, 3977633, 4701541, 4852439, 5126799, 5327585, 5332569, 5524621, 5566639, 5693197, 5744109, 5749445, 5988499, 5991033, 6073341, 6210521, 6227553, 6237957, 6279111, 6283801, 6340049, 6410359, 6424421, 6438483, 6484881, 6580907, 6635779, 6731805, 6800395, 6814113, 6910139, 6937575, 6999541, 7025769, 7115909, 7143795, 7225653, 7248707, 7376551, 7379847, 7432303, 7458531, 7458859, 7510987, 7582321]
private def foldedDedup1 : List ℕ := [7596039, 7615899, 7655241, 7720811, 7733925, 7746937, 8007579, 8076169, 8088003, 8166687, 8179801, 8271599, 8281939, 8297827, 8363397, 8391683, 8402739, 8405401, 8446555, 8460273, 8494537, 8501427, 8520765, 8586335, 8597453, 8599449, 8652325, 8679761, 8707197, 8748351, 8783045, 8830659, 9124009, 9163351, 9176465, 9255149, 9268263, 9635455, 9714139, 9779709, 9792823, 9805937, 9950191, 10015761, 10055103]
private def foldedDedup2 : List ℕ := [10146901, 10251813, 10317383, 10396067, 10553435, 10566549, 10579663, 10802601, 10986197, 11038653, 11091109, 11222249, 11235363, 11300933, 11418959, 11471415, 11523871, 11655011, 11746809, 11773037, 11799265, 11891063, 12022203, 12035317, 12114001, 12153343, 12166457, 12179571, 12245141, 12310711, 12336939, 12363167, 12441851, 12520535, 12533649, 12559877, 12612333, 12704131, 12717245, 12756587, 12795929, 12822157, 12874613, 12900841, 12966411]
private def foldedDedup : List ℕ := foldedDedup0 ++ foldedDedup1 ++ foldedDedup2

private def folded6557 : List ℕ := dedup6557.map (foldedAddress 56000002 6557)
private def folded6859 : List ℕ := dedup6859.map (foldedAddress 56000002 6859)
private def folded7031 : List ℕ := dedup7031.map (foldedAddress 56000002 7031)
private def foldedRaw : List ℕ := folded6557 ++ folded6859 ++ folded7031

private theorem foldedDedup0_sorted : sortedNat foldedDedup0 = true := rfl
private theorem foldedDedup1_sorted : sortedNat foldedDedup1 = true := rfl
private theorem foldedDedup2_sorted : sortedNat foldedDedup2 = true := rfl
private theorem foldedDedup_sorted : sortedNat foldedDedup = true := by
  have h01 : sortedNat (foldedDedup0 ++ foldedDedup1) = true :=
    sortedNat_append (a := foldedDedup0.dropLast) (x := 7582321) (y := 7596039)
      foldedDedup0_sorted foldedDedup1_sorted (by norm_num)
  exact sortedNat_append (a := (foldedDedup0 ++ foldedDedup1).dropLast) (x := 10055103) (y := 10146901)
    h01 foldedDedup2_sorted (by norm_num)

private theorem folded6557_sub : folded6557.all (fun x => foldedDedup.contains x) = true := rfl
private theorem folded6859_sub : folded6859.all (fun x => foldedDedup.contains x) = true := rfl
private theorem folded7031_sub : folded7031.all (fun x => foldedDedup.contains x) = true := rfl
private theorem foldedDedup0_sub : foldedDedup0.all (fun x => foldedRaw.contains x) = true := rfl
private theorem foldedDedup1_sub : foldedDedup1.all (fun x => foldedRaw.contains x) = true := rfl
private theorem foldedDedup2_sub : foldedDedup2.all (fun x => foldedRaw.contains x) = true := rfl

private theorem foldedRaw_sub : foldedRaw.all (fun x => foldedDedup.contains x) = true := by
  simp only [foldedRaw, List.all_append, folded6557_sub, folded6859_sub, folded7031_sub, Bool.and_self]

private theorem foldedDedup_sub : foldedDedup.all (fun x => foldedRaw.contains x) = true := by
  simp only [foldedDedup, List.all_append, foldedDedup0_sub, foldedDedup1_sub, foldedDedup2_sub, Bool.and_self]

/-- Exact B116 weights at every unpaid coordinate of the E10 fixture. -/
theorem unpaid_weights_56000002 :
    weight 56000002 383 7483 6557 = 93 ∧ weight 56000002 383 7483 6859 = 43 ∧
      weight 56000002 383 7483 7031 = 14 := by
  simp only [weight, placements_6557_eq, placements_6859_eq, placements_7031_eq,
    List.toFinset_card_of_nodup (nodup_of_sortedPairs dedup6557_sorted),
    List.toFinset_card_of_nodup (nodup_of_sortedPairs dedup6859_sorted),
    List.toFinset_card_of_nodup (nodup_of_sortedPairs dedup7031_sorted)]
  exact ⟨rfl, rfl, rfl⟩

/-- Physical unordered endpoint pairs occupied by the complete unpaid support. -/
theorem distinct_folded_56000002 :
    (foldedCredit 56000002 383 7483 {6557,6859,7031} (Finset.Icc 2 28000001)).card = 135 := by
  rw [folded_full_tile (by norm_num : 1 ≤ 383)]
  simp only [Finset.biUnion_insert, Finset.singleton_biUnion,
    placements_6557_eq, placements_6859_eq, placements_7031_eq]
  have heq :
      ((dedup6557.toFinset).image (foldedAddress 56000002 6557) ∪
        ((dedup6859.toFinset).image (foldedAddress 56000002 6859) ∪
          (dedup7031.toFinset).image (foldedAddress 56000002 7031))) = foldedDedup.toFinset := by
    rw [← toFinset_eq_of_cover foldedRaw_sub foldedDedup_sub]
    ext x
    simp only [Finset.mem_union, Finset.mem_image, List.mem_toFinset, foldedRaw,
      List.mem_append, folded6557, folded6859, folded7031, List.mem_map, or_assoc]
  rw [heq, List.toFinset_card_of_nodup (nodup_of_sortedNat foldedDedup_sorted)]
  rfl

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.HistoricalPlacementWeights
