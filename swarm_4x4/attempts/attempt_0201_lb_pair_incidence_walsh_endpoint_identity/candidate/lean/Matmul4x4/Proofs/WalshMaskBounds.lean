import Matmul4x4.Proofs.WalshEnvelope

namespace Matmul4x4.Proofs.WalshMaskBounds
open Pigeonhole EndpointStarBudget WalshEnvelope

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private def xt (a : Nat) := (2*a) ^^^ (if a.testBit 3 then 19 else 0)
private def mul (a b : Nat) :=
  (if b.testBit 0 then a else 0) ^^^ (if b.testBit 1 then xt a else 0) ^^^
  (if b.testBit 2 then xt (xt a) else 0) ^^^ (if b.testBit 3 then xt (xt (xt a)) else 0)
private def squaring : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => squaring n (mul x x)

/-- The semilinear change of four-bit character coordinates f ↦ a f^(2^j)
in the companion basis with modulus x⁴+x+1; one such change moves an entire high mask. -/
def moved (h : Nat) (a : F) (j : Fin 4) := sumList
  (fun f : F => if high h f then 2^(mul a.val (squaring j.val f.val)) else 0) (finList 16)

private def part624_0 : List Nat := [624, 2188, 5378, 8332, 10252, 10372]
private theorem checked624_0 : part624_0.all (fun h => decide (ceiling h 0 16 2≤32 ∧ eligibleLimit h 0≤21)) = true := by decide

private def part624_1 : List Nat := [10376, 16496, 16944, 16976, 16992, 34050]
private theorem checked624_1 : part624_1.all (fun h => decide (ceiling h 0 16 2≤32 ∧ eligibleLimit h 0≤21)) = true := by decide

private def part624_2 : List Nat := [37122, 37890, 38144]
private theorem checked624_2 : part624_2.all (fun h => decide (ceiling h 0 16 2≤32 ∧ eligibleLimit h 0≤21)) = true := by decide

private def orbit624 := part624_0 ++ part624_1 ++ part624_2
private theorem covers624 : ∀ (a : F) (j : Fin 4), 0<a.val → moved 624 a j∈orbit624 := by decide
theorem bound624 (a : F) (j : Fin 4) (ha : 0<a.val) :
    ceiling (moved 624 a j) 0 16 2≤32 ∧ eligibleLimit (moved 624 a j) 0≤21 := by
  have allv : orbit624.all (fun h => decide (ceiling h 0 16 2≤32 ∧ eligibleLimit h 0≤21))=true := by
    simp only [orbit624, List.all_append, checked624_0, checked624_1, checked624_2, Bool.true_and]
  exact of_decide_eq_true (List.all_eq_true.mp allv _ (covers624 a j ha))

private def part112_0 : List Nat := [112, 140, 560, 592, 608, 1282]
private theorem checked112_0 : part112_0.all (fun h => decide (ceiling h 2 12 2≤24)) = true := by decide

private def part112_1 : List Nat := [2060, 2180, 2184, 4354, 5122, 5376]
private theorem checked112_1 : part112_1.all (fun h => decide (ceiling h 2 12 2≤24)) = true := by decide

private def part112_2 : List Nat := [8204, 8324, 8328, 10244, 10248, 10368]
private theorem checked112_2 : part112_2.all (fun h => decide (ceiling h 2 12 2≤24)) = true := by decide

private def part112_3 : List Nat := [16432, 16464, 16480, 16912, 16928, 16960]
private theorem checked112_3 : part112_3.all (fun h => decide (ceiling h 2 12 2≤24)) = true := by decide

private def part112_4 : List Nat := [33026, 33794, 34048, 36866, 37120, 37888]
private theorem checked112_4 : part112_4.all (fun h => decide (ceiling h 2 12 2≤24)) = true := by decide

private def orbit112 := part112_0 ++ part112_1 ++ part112_2 ++ part112_3 ++ part112_4
private theorem covers112 : ∀ (a : F) (j : Fin 4), 0<a.val → moved 112 a j∈orbit112 := by decide
theorem bound112 (a : F) (j : Fin 4) (ha : 0<a.val) :
    ceiling (moved 112 a j) 2 12 2≤24 := by
  have allv : orbit112.all (fun h => decide (ceiling h 2 12 2≤24))=true := by
    simp only [orbit112, List.all_append, checked112_0, checked112_1, checked112_2, checked112_3, checked112_4, Bool.true_and]
  exact of_decide_eq_true (List.all_eq_true.mp allv _ (covers112 a j ha))

private def part430_0 : List Nat := [430, 1146, 2488, 2638, 2860, 3858]
private theorem checked430_0 : part430_0.all (fun h => decide (ceiling h 0 30 2≤90)) = true := by decide

private def part430_1 : List Nat := [4214, 4716, 5572, 6564, 7250, 7444]
private theorem checked430_1 : part430_1.all (fun h => decide (ceiling h 0 30 2≤90)) = true := by decide

private def part430_2 : List Nat := [7812, 8882, 9892, 10570, 11968, 12852]
private theorem checked430_2 : part430_2.all (fun h => decide (ceiling h 0 30 2≤90)) = true := by decide

private def part430_3 : List Nat := [13066, 13410, 14610, 17500, 17768, 18066]
private theorem checked430_3 : part430_3.all (fun h => decide (ceiling h 0 30 2≤90)) = true := by decide

private def part430_4 : List Nat := [18182, 18610, 19512, 21154, 22680, 24654]
private theorem checked430_4 : part430_4.all (fun h => decide (ceiling h 0 30 2≤90)) = true := by decide

private def part430_5 : List Nat := [24916, 25536, 26384, 29832, 30912, 30984]
private theorem checked430_5 : part430_5.all (fun h => decide (ceiling h 0 30 2≤90)) = true := by decide

private def part430_6 : List Nat := [32926, 33674, 34272, 35432, 37328, 37460]
private theorem checked430_6 : part430_6.all (fun h => decide (ceiling h 0 30 2≤90)) = true := by decide

private def part430_7 : List Nat := [37656, 38088, 41140, 41808, 42136, 43078]
private theorem checked430_7 : part430_7.all (fun h => decide (ceiling h 0 30 2≤90)) = true := by decide

private def part430_8 : List Nat := [44066, 44548, 46120, 49542, 50468, 51552]
private theorem checked430_8 : part430_8.all (fun h => decide (ceiling h 0 30 2≤90)) = true := by decide

private def part430_9 : List Nat := [51904, 52230, 53770, 55840, 57372, 61474]
private theorem checked430_9 : part430_9.all (fun h => decide (ceiling h 0 30 2≤90)) = true := by decide

private def orbit430 := part430_0 ++ part430_1 ++ part430_2 ++ part430_3 ++ part430_4 ++ part430_5 ++ part430_6 ++ part430_7 ++ part430_8 ++ part430_9
private theorem covers430 : ∀ (a : F) (j : Fin 4), 0<a.val → moved 430 a j∈orbit430 := by decide
theorem bound430 (a : F) (j : Fin 4) (ha : 0<a.val) :
    ceiling (moved 430 a j) 0 30 2≤90 := by
  have allv : orbit430.all (fun h => decide (ceiling h 0 30 2≤90))=true := by
    simp only [orbit430, List.all_append, checked430_0, checked430_1, checked430_2, checked430_3, checked430_4, checked430_5, checked430_6, checked430_7, checked430_8, checked430_9, Bool.true_and]
  exact of_decide_eq_true (List.all_eq_true.mp allv _ (covers430 a j ha))

private def part486_0 : List Nat := [486, 970, 1258, 1614, 3282, 3610]
private theorem checked486_0 : part486_0.all (fun h => decide (ceiling h 0 30 2≤89)) = true := by decide

private def part486_1 : List Nat := [3880, 4310, 5676, 5832, 8626, 9002]
private theorem checked486_1 : part486_1.all (fun h => decide (ceiling h 0 30 2≤89)) = true := by decide

private def part486_2 : List Nat := [9576, 9922, 10008, 10144, 10594, 12514]
private theorem checked486_2 : part486_2.all (fun h => decide (ceiling h 0 30 2≤89)) = true := by decide

private def part486_3 : List Nat := [13092, 14640, 18058, 18188, 20558, 20900]
private theorem checked486_3 : part486_3.all (fun h => decide (ceiling h 0 30 2≤89)) = true := by decide

private def part486_4 : List Nat := [21126, 21532, 21700, 22722, 22804, 24068]
private theorem checked486_4 : part486_4.all (fun h => decide (ceiling h 0 30 2≤89)) = true := by decide

private def part486_5 : List Nat := [25026, 25892, 28710, 28968, 28996, 30216]
private theorem checked486_5 : part486_5.all (fun h => decide (ceiling h 0 30 2≤89)) = true := by decide

private def part486_6 : List Nat := [32986, 34456, 34994, 35128, 35280, 35522]
private theorem checked486_6 : part486_6.all (fun h => decide (ceiling h 0 30 2≤89)) = true := by decide

private def part486_7 : List Nat := [36372, 36424, 38996, 39448, 41268, 41440]
private theorem checked486_7 : part486_7.all (fun h => decide (ceiling h 0 30 2≤89)) = true := by decide

private def part486_8 : List Nat := [42536, 43090, 43792, 44080, 49350, 51222]
private theorem checked486_8 : part486_8.all (fun h => decide (ceiling h 0 30 2≤89)) = true := by decide

private def part486_9 : List Nat := [52248, 53772, 55332, 55440, 59680, 61460]
private theorem checked486_9 : part486_9.all (fun h => decide (ceiling h 0 30 2≤89)) = true := by decide

private def orbit486 := part486_0 ++ part486_1 ++ part486_2 ++ part486_3 ++ part486_4 ++ part486_5 ++ part486_6 ++ part486_7 ++ part486_8 ++ part486_9
private theorem covers486 : ∀ (a : F) (j : Fin 4), 0<a.val → moved 486 a j∈orbit486 := by decide
theorem bound486 (a : F) (j : Fin 4) (ha : 0<a.val) :
    ceiling (moved 486 a j) 0 30 2≤89 := by
  have allv : orbit486.all (fun h => decide (ceiling h 0 30 2≤89))=true := by
    simp only [orbit486, List.all_append, checked486_0, checked486_1, checked486_2, checked486_3, checked486_4, checked486_5, checked486_6, checked486_7, checked486_8, checked486_9, Bool.true_and]
  exact of_decide_eq_true (List.all_eq_true.mp allv _ (covers486 a j ha))

private def part754_0 : List Nat := [754, 1656, 2254, 3724, 5570, 5898]
private theorem checked754_0 : part754_0.all (fun h => decide (ceiling h 0 30 2≤72)) = true := by decide

private def part754_1 : List Nat := [8398, 8620, 9072, 9868, 10438, 10442]
private theorem checked754_1 : part754_1.all (fun h => decide (ceiling h 0 30 2≤72)) = true := by decide

private def part754_2 : List Nat := [10540, 10660, 10664, 11788, 11912, 13602]
private theorem checked754_2 : part754_2.all (fun h => decide (ceiling h 0 30 2≤72)) = true := by decide

private def part754_3 : List Nat := [16626, 17106, 17122, 17976, 18008, 18024]
private theorem checked754_3 : part754_3.all (fun h => decide (ceiling h 0 30 2≤72)) = true := by decide

private def part754_4 : List Nat := [20596, 21044, 21076, 21092, 21766, 22668]
private theorem checked754_4 : part754_4.all (fun h => decide (ceiling h 0 30 2≤72)) = true := by decide

private def part754_5 : List Nat := [24944, 25392, 25440, 28812, 30732, 30852]
private theorem checked754_5 : part754_5.all (fun h => decide (ceiling h 0 30 2≤72)) = true := by decide

private def part754_6 : List Nat := [34242, 34570, 34972, 35440, 36114, 37314]
private theorem checked754_6 : part754_6.all (fun h => decide (ceiling h 0 30 2≤72)) = true := by decide

private def part754_7 : List Nat := [38082, 38410, 38664, 39186, 39954, 40208]
private theorem checked754_7 : part754_7.all (fun h => decide (ceiling h 0 30 2≤72)) = true := by decide

private def part754_8 : List Nat := [42274, 43036, 43156, 43160, 45346, 46368]
private theorem checked754_8 : part754_8.all (fun h => decide (ceiling h 0 30 2≤72)) = true := by decide

private def part754_9 : List Nat := [51312, 51760, 51792, 53510, 54278, 54532]
private theorem checked754_9 : part754_9.all (fun h => decide (ceiling h 0 30 2≤72)) = true := by decide

private def orbit754 := part754_0 ++ part754_1 ++ part754_2 ++ part754_3 ++ part754_4 ++ part754_5 ++ part754_6 ++ part754_7 ++ part754_8 ++ part754_9
private theorem covers754 : ∀ (a : F) (j : Fin 4), 0<a.val → moved 754 a j∈orbit754 := by decide
theorem bound754 (a : F) (j : Fin 4) (ha : 0<a.val) :
    ceiling (moved 754 a j) 0 30 2≤72 := by
  have allv : orbit754.all (fun h => decide (ceiling h 0 30 2≤72))=true := by
    simp only [orbit754, List.all_append, checked754_0, checked754_1, checked754_2, checked754_3, checked754_4, checked754_5, checked754_6, checked754_7, checked754_8, checked754_9, Bool.true_and]
  exact of_decide_eq_true (List.all_eq_true.mp allv _ (covers754 a j ha))

private def part1386_0 : List Nat := [1386, 2872, 3666, 4518, 5324, 9098]
private theorem checked1386_0 : part1386_0.all (fun h => decide (ceiling h 0 30 2≤94)) = true := by decide

private def part1386_1 : List Nat := [9952, 10418, 12844, 14612, 16974, 18212]
private theorem checked1386_1 : part1386_1.all (fun h => decide (ceiling h 0 30 2≤94)) = true := by decide

private def part1386_2 : List Nat := [19484, 22146, 22736, 25028, 28770, 29960]
private theorem checked1386_2 : part1386_2.all (fun h => decide (ceiling h 0 30 2≤94)) = true := by decide

private def part1386_3 : List Nat := [33264, 33946, 35528, 36950, 40452, 42768]
private theorem checked1386_3 : part1386_3.all (fun h => decide (ceiling h 0 30 2≤94)) = true := by decide

private def part1386_4 : List Nat := [43330, 44072, 51334, 53784, 55584, 57396]
private theorem checked1386_4 : part1386_4.all (fun h => decide (ceiling h 0 30 2≤94)) = true := by decide

private def orbit1386 := part1386_0 ++ part1386_1 ++ part1386_2 ++ part1386_3 ++ part1386_4
private theorem covers1386 : ∀ (a : F) (j : Fin 4), 0<a.val → moved 1386 a j∈orbit1386 := by decide
theorem bound1386 (a : F) (j : Fin 4) (ha : 0<a.val) :
    ceiling (moved 1386 a j) 0 30 2≤94 := by
  have allv : orbit1386.all (fun h => decide (ceiling h 0 30 2≤94))=true := by
    simp only [orbit1386, List.all_append, checked1386_0, checked1386_1, checked1386_2, checked1386_3, checked1386_4, Bool.true_and]
  exact of_decide_eq_true (List.all_eq_true.mp allv _ (covers1386 a j ha))

private def part1506_0 : List Nat := [1506, 1626, 1746, 2762, 3640, 3784]
private theorem checked1506_0 : part1506_0.all (fun h => decide (ceiling h 0 30 2≤91)) = true := by decide

private def part1506_1 : List Nat := [4550, 5772, 8618, 8650, 8930, 9004]
private theorem checked1506_1 : part1506_1.all (fun h => decide (ceiling h 0 30 2≤91)) = true := by decide

private def part1506_2 : List Nat := [9184, 9570, 9772, 10672, 13608, 14088]
private theorem checked1506_2 : part1506_2.all (fun h => decide (ceiling h 0 30 2≤91)) = true := by decide

private def part1506_3 : List Nat := [14628, 17996, 18216, 18642, 20582, 20706]
private theorem checked1506_3 : part1506_3.all (fun h => decide (ceiling h 0 30 2≤91)) = true := by decide

private def part1506_4 : List Nat := [20870, 21068, 21644, 22022, 22026, 22556]
private theorem checked1506_4 : part1506_4.all (fun h => decide (ceiling h 0 30 2≤91)) = true := by decide

private def part1506_5 : List Nat := [24774, 24884, 26400, 28724, 28868, 30980]
private theorem checked1506_5 : part1506_5.all (fun h => decide (ceiling h 0 30 2≤91)) = true := by decide

private def part1506_6 : List Nat := [33994, 34442, 34584, 34966, 35014, 35184]
private theorem checked1506_6 : part1506_6.all (fun h => decide (ceiling h 0 30 2≤91)) = true := by decide

private def part1506_7 : List Nat := [35384, 36624, 37074, 38994, 39956, 41328]
private theorem checked1506_7 : part1506_7.all (fun h => decide (ceiling h 0 30 2≤91)) = true := by decide

private def part1506_8 : List Nat := [43184, 43282, 43298, 44056, 44552, 51228]
private theorem checked1506_8 : part1506_8.all (fun h => decide (ceiling h 0 30 2≤91)) = true := by decide

private def part1506_9 : List Nat := [51408, 53540, 53780, 55824, 56324, 61728]
private theorem checked1506_9 : part1506_9.all (fun h => decide (ceiling h 0 30 2≤91)) = true := by decide

private def orbit1506 := part1506_0 ++ part1506_1 ++ part1506_2 ++ part1506_3 ++ part1506_4 ++ part1506_5 ++ part1506_6 ++ part1506_7 ++ part1506_8 ++ part1506_9
private theorem covers1506 : ∀ (a : F) (j : Fin 4), 0<a.val → moved 1506 a j∈orbit1506 := by decide
theorem bound1506 (a : F) (j : Fin 4) (ha : 0<a.val) :
    ceiling (moved 1506 a j) 0 30 2≤91 := by
  have allv : orbit1506.all (fun h => decide (ceiling h 0 30 2≤91))=true := by
    simp only [orbit1506, List.all_append, checked1506_0, checked1506_1, checked1506_2, checked1506_3, checked1506_4, checked1506_5, checked1506_6, checked1506_7, checked1506_8, checked1506_9, Bool.true_and]
  exact of_decide_eq_true (List.all_eq_true.mp allv _ (covers1506 a j ha))

private def part1738_0 : List Nat := [1738, 8674, 10024, 20678, 22028, 28964]
private theorem checked1738_0 : part1738_0.all (fun h => decide (ceiling h 0 30 2≤84)) = true := by decide

private def part1738_1 : List Nat := [35026, 36376, 43312, 55316]
private theorem checked1738_1 : part1738_1.all (fun h => decide (ceiling h 0 30 2≤84)) = true := by decide

private def orbit1738 := part1738_0 ++ part1738_1
private theorem covers1738 : ∀ (a : F) (j : Fin 4), 0<a.val → moved 1738 a j∈orbit1738 := by decide
theorem bound1738 (a : F) (j : Fin 4) (ha : 0<a.val) :
    ceiling (moved 1738 a j) 0 30 2≤84 := by
  have allv : orbit1738.all (fun h => decide (ceiling h 0 30 2≤84))=true := by
    simp only [orbit1738, List.all_append, checked1738_0, checked1738_1, Bool.true_and]
  exact of_decide_eq_true (List.all_eq_true.mp allv _ (covers1738 a j ha))

private def part2476_0 : List Nat := [2476, 4724, 7442, 10318, 11908, 17074]
private theorem checked2476_0 : part2476_0.all (fun h => decide (ceiling h 0 30 2≤76)) = true := by decide

private def part2476_1 : List Nat := [17528, 25424, 30856, 37642, 38336, 41116]
private theorem checked2476_1 : part2476_1.all (fun h => decide (ceiling h 0 30 2≤76)) = true := by decide

private def part2476_2 : List Nat := [46114, 50438, 51808]
private theorem checked2476_2 : part2476_2.all (fun h => decide (ceiling h 0 30 2≤76)) = true := by decide

private def orbit2476 := part2476_0 ++ part2476_1 ++ part2476_2
private theorem covers2476 : ∀ (a : F) (j : Fin 4), 0<a.val → moved 2476 a j∈orbit2476 := by decide
theorem bound2476 (a : F) (j : Fin 4) (ha : 0<a.val) :
    ceiling (moved 2476 a j) 0 30 2≤76 := by
  have allv : orbit2476.all (fun h => decide (ceiling h 0 30 2≤76))=true := by
    simp only [orbit2476, List.all_append, checked2476_0, checked2476_1, checked2476_2, Bool.true_and]
  exact of_decide_eq_true (List.all_eq_true.mp allv _ (covers2476 a j ha))

private def part2668_0 : List Nat := [2668, 5234, 7556, 8884, 14602, 18194]
private theorem checked2668_0 : part2668_0.all (fun h => decide (ceiling h 0 30 2≤100)) = true := by decide

private def part2668_1 : List Nat := [18616, 24668, 27328, 33166, 37712, 44038]
private theorem checked2668_1 : part2668_1.all (fun h => decide (ceiling h 0 30 2≤100)) = true := by decide

private def part2668_2 : List Nat := [46216, 50528, 53794]
private theorem checked2668_2 : part2668_2.all (fun h => decide (ceiling h 0 30 2≤100)) = true := by decide

private def orbit2668 := part2668_0 ++ part2668_1 ++ part2668_2
private theorem covers2668 : ∀ (a : F) (j : Fin 4), 0<a.val → moved 2668 a j∈orbit2668 := by decide
theorem bound2668 (a : F) (j : Fin 4) (ha : 0<a.val) :
    ceiling (moved 2668 a j) 0 30 2≤100 := by
  have allv : orbit2668.all (fun h => decide (ceiling h 0 30 2≤100))=true := by
    simp only [orbit2668, List.all_append, checked2668_0, checked2668_1, checked2668_2, Bool.true_and]
  exact of_decide_eq_true (List.all_eq_true.mp allv _ (covers2668 a j ha))

end Matmul4x4.Proofs.WalshMaskBounds
