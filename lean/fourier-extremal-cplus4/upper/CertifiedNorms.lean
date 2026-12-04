import NormSum
import NormBlock0
import NormBlock1
import NormBlock2
import NormBlock3
import NormBlock4
import NormBlock5
import NormBlock6
import NormBlock7
import NormBlock8
open Real Set MeasureTheory Finset
noncomputable section
namespace SplineGap
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
private def zeroCapList : List ℕ := [690782179526, 689218904867, 686093375831, 681407382269, 675163113991, 667362889392, 658009199184, 647105176816, 634655410621, 620666777851, 605148791724, 588112904723, 569570382940, 549528788529, 527987737982, 504935316047, 480347119693, 454190154070, 426433502085, 397066733215, 366125444705, 333721355844, 300072391454, 265526696407, 230574028405, 195838856573, 162051853300, 130000051408, 100460129818, 74123205754, 51522198837, 32973522958, 18543201704, 8043688301, 1517734091, 2982360741, 4767974152, 4987635949, 4277644097, 3161768591, 2019559712, 1080324437, 439735999, 92326479, 28859150, 17991898, 53437330, 114495849, 140551122, 128886876, 92816298, 50660497, 17183047, 2600458, 3816810, 2452668, 9774719, 14589130, 14625276, 10902878, 5831870, 1675414, 449264, 554493, 387519, 1301689, 1675342, 1408564, 806074, 246612, 55721, 72686, 38970, 122064, 129046, 73835, 15152, 10564, 5008, 17998, 23429, 12767, 3098, 6163, 2987, 12674, 17611, 12003, 2498, 1874, 9977, 34629, 60136, 72503, 65600, 44792, 21904, 6389, 601, 350, 273, 299, 52, 27, 61, 67, 14, 4, 20, 20, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def zeroCap (j : ℕ) : ℚ := ((zeroCapList[j]?.getD 0:ℕ):ℚ)/1000000000000
private def firstCapList : List ℕ := [781727041, 2344647720, 3906105332, 5465511741, 7022638840, 8577403265, 10129469225, 11677825959, 13220567423, 14755101992, 16278926089, 17790910055, 19292799128, 20790389005, 22293676517, 23815294611, 25366772509, 26952619674, 28562854532, 30165262965, 31699210396, 33073062932, 34167045703, 34842611486, 34958170809, 34389552680, 33052149376, 30920727289, 28042690125, 24541341332, 20607356562, 16478935649, 12413451876, 8655286127, 5405454228, 2798365523, 889639133, 366393418, 988833395, 1179566524, 1066927035, 796161077, 486609647, 220018995, 42905481, 53387969, 71521342, 45901382, 10642915, 26850077, 42090384, 39689664, 26113326, 9816348, 3072005, 7863504, 6886267, 2453664, 2184459, 4831329, 4916837, 3202269, 1007645, 568747, 1074470, 715237, 170638, 501537, 636244, 444568, 144099, 68382, 116783, 51096, 33002, 67019, 45457, 9643, 19143, 14353, 5410, 15096, 10968, 3675, 11312, 9646, 2953, 9651, 8818, 4749, 19517, 27615, 20884, 5522, 15576, 23901, 20208, 10533, 2519, 588, 385, 243, 194, 67, 64, 44, 43, 16, 15, 13, 13, 3, 3, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def firstCap (j : ℕ) : ℚ := ((firstCapList[j]?.getD 0:ℕ):ℚ)/1000000000000
private def secondCapList : List ℕ := [1563362720, 1562319994, 1560496771, 1558281739, 1555965573, 1553514926, 1550452788, 1545939869, 1539098132, 1529531606, 1517901976, 1506335503, 1498404345, 1498466444, 1510276330, 1534981456, 1568853547, 1601310680, 1613898232, 1580860426, 1471717234, 1255868975, 908739290, 418445586, 233375150, 943277087, 1735964776, 2519037666, 3216342886, 3754237720, 4073547781, 4139848553, 3949869452, 3532562365, 2944492646, 2260426548, 1561008596, 920001578, 393571257, 75830311, 214289797, 307154862, 298281544, 228082993, 135344887, 50334245, 13237029, 37228109, 39065758, 24793064, 6300873, 9380936, 16297540, 15148945, 9006149, 2114969, 3275811, 5024121, 3875250, 1329143, 1017197, 2178160, 2020274, 1054708, 226114, 622288, 672823, 340927, 97945, 285820, 280391, 130929, 35856, 90532, 65331, 15183, 38844, 36731, 9969, 15198, 17496, 4996, 10531, 13090, 4557, 7117, 11467, 5235, 7146, 16060, 13909, 4090, 13875, 20341, 14491, 3463, 8086, 9876, 5606, 1049, 787, 309, 276, 149, 105, 67, 54, 37, 26, 18, 14, 10, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def secondCap (j : ℕ) : ℚ := ((secondCapList[j]?.getD 0:ℕ):ℚ)/1000000000000
private def riseCapList : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 354858195, 988833395, 1179566524, 1066927035, 796161077, 486609647, 220018995, 40381686, 0, 0, 0, 2354984, 26850077, 42090384, 39689664, 26113326, 9816348, 280834, 0, 0, 484, 2184459, 4831329, 4916837, 3202269, 1007645, 965, 0, 0, 73201, 501537, 636244, 444568, 144099, 364, 0, 0, 32882, 67019, 45457, 6979, 0, 0, 4633, 15096, 10968, 848, 0, 0, 1730, 9651, 8818, 637, 0, 0, 0, 1381, 15576, 23901, 20208, 10533, 2519, 6, 1, 243, 194, 3, 0, 44, 43, 1, 1, 13, 13, 1, 1, 2, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def riseCap (j : ℕ) : ℚ := ((riseCapList[j]?.getD 0:ℕ):ℚ)/1000000000000
private theorem allNorms (j : ℕ) (h : j<163) : LocalNorms j (zeroCap j) (firstCap j) (secondCap j) (riseCap j) := by
  interval_cases j
  · exact normCell0
  · exact normCell1
  · exact normCell2
  · exact normCell3
  · exact normCell4
  · exact normCell5
  · exact normCell6
  · exact normCell7
  · exact normCell8
  · exact normCell9
  · exact normCell10
  · exact normCell11
  · exact normCell12
  · exact normCell13
  · exact normCell14
  · exact normCell15
  · exact normCell16
  · exact normCell17
  · exact normCell18
  · exact normCell19
  · exact normCell20
  · exact normCell21
  · exact normCell22
  · exact normCell23
  · exact normCell24
  · exact normCell25
  · exact normCell26
  · exact normCell27
  · exact normCell28
  · exact normCell29
  · exact normCell30
  · exact normCell31
  · exact normCell32
  · exact normCell33
  · exact normCell34
  · exact normCell35
  · exact normCell36
  · exact normCell37
  · exact normCell38
  · exact normCell39
  · exact normCell40
  · exact normCell41
  · exact normCell42
  · exact normCell43
  · exact normCell44
  · exact normCell45
  · exact normCell46
  · exact normCell47
  · exact normCell48
  · exact normCell49
  · exact normCell50
  · exact normCell51
  · exact normCell52
  · exact normCell53
  · exact normCell54
  · exact normCell55
  · exact normCell56
  · exact normCell57
  · exact normCell58
  · exact normCell59
  · exact normCell60
  · exact normCell61
  · exact normCell62
  · exact normCell63
  · exact normCell64
  · exact normCell65
  · exact normCell66
  · exact normCell67
  · exact normCell68
  · exact normCell69
  · exact normCell70
  · exact normCell71
  · exact normCell72
  · exact normCell73
  · exact normCell74
  · exact normCell75
  · exact normCell76
  · exact normCell77
  · exact normCell78
  · exact normCell79
  · exact normCell80
  · exact normCell81
  · exact normCell82
  · exact normCell83
  · exact normCell84
  · exact normCell85
  · exact normCell86
  · exact normCell87
  · exact normCell88
  · exact normCell89
  · exact normCell90
  · exact normCell91
  · exact normCell92
  · exact normCell93
  · exact normCell94
  · exact normCell95
  · exact normCell96
  · exact normCell97
  · exact normCell98
  · exact normCell99
  · exact normCell100
  · exact normCell101
  · exact normCell102
  · exact normCell103
  · exact normCell104
  · exact normCell105
  · exact normCell106
  · exact normCell107
  · exact normCell108
  · exact normCell109
  · exact normCell110
  · exact normCell111
  · exact normCell112
  · exact normCell113
  · exact normCell114
  · exact normCell115
  · exact normCell116
  · exact normCell117
  · exact normCell118
  · exact normCell119
  · exact normCell120
  · exact normCell121
  · exact normCell122
  · exact normCell123
  · exact normCell124
  · exact normCell125
  · exact normCell126
  · exact normCell127
  · exact normCell128
  · exact normCell129
  · exact normCell130
  · exact normCell131
  · exact normCell132
  · exact normCell133
  · exact normCell134
  · exact normCell135
  · exact normCell136
  · exact normCell137
  · exact normCell138
  · exact normCell139
  · exact normCell140
  · exact normCell141
  · exact normCell142
  · exact normCell143
  · exact normCell144
  · exact normCell145
  · exact normCell146
  · exact normCell147
  · exact normCell148
  · exact normCell149
  · exact normCell150
  · exact normCell151
  · exact normCell152
  · exact normCell153
  · exact normCell154
  · exact normCell155
  · exact normCell156
  · exact normCell157
  · exact normCell158
  · exact normCell159
  · exact normCell160
  · exact normCell161
  · exact normCell162
theorem W_sup (t : ℝ) : |W t| ≤ 0.692 := by
  by_cases ht : |t| ≤ radius
  · let a := 28*|t|
    let m := min ⌊a⌋₊ 162
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have ha' : a ≤ 163 := by dsimp [radius] at ht; dsimp [a]; linarith
    have hl : (m:ℝ) ≤ a := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le ha)
    have hu : a ≤ (m:ℝ)+1 := by
      by_cases hf : ⌊a⌋₊ ≤ 162
      · simpa [m,min_eq_left hf] using (Nat.lt_floor_add_one a).le
      · norm_num [m,min_eq_right (le_of_not_ge hf)]; exact ha'
    have h := (allNorms m (lt_of_le_of_lt (min_le_right _ _) (by decide))).sup (a-m) ⟨by linarith, by linarith⟩
    rw [show (m:ℝ)+(a-m) = a by ring] at h
    have hh : v0 a = W |t| := by unfold v0 a; congr 1; ring
    rw [hh] at h
    by_cases hsign : 0≤t
    · simpa [abs_of_nonneg hsign] using h
    · simpa [abs_of_neg (lt_of_not_ge hsign),W_even] using h
  · have h0 : W t = 0 := Function.notMem_support.mp (fun hh => ht (abs_le.mpr (W_support hh)))
    norm_num [h0]
theorem norm0Bound : (∫ t, |W t|) ≤ 1004/1000 := by
  rw [norm0Sum]
  have h := Finset.sum_le_sum (s := range 163) (fun j hj => (allNorms j (mem_range.mp hj)).i0)
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤1/14)).trans
  have q : (1/14:ℚ)*(∑ j ∈ range 163, zeroCap j) ≤ 1004/1000 := by decide +kernel
  simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_sum,Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr q
theorem norm1Bound : (∫ t, |deriv W t|) ≤ 1404/1000 := by
  rw [norm1Sum]
  have h := Finset.sum_le_sum (s := range 163) (fun j hj => (allNorms j (mem_range.mp hj)).i1)
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2)).trans
  have q : (2:ℚ)*(∑ j ∈ range 163, firstCap j) ≤ 1404/1000 := by decide +kernel
  simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_sum,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr q
theorem norm2Bound : (∫ t, |deriv (deriv W) t|) ≤ 4071/1000 := by
  rw [norm2Sum]
  have h := Finset.sum_le_sum (s := range 163) (fun j hj => (allNorms j (mem_range.mp hj)).i2)
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤56)).trans
  have q : (56:ℚ)*(∑ j ∈ range 163, secondCap j) ≤ 4071/1000 := by decide +kernel
  simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_sum,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr q
private def boundaryRow : List ℤ := [714548937114178652928332, -184309500818290220844172, 8993088371082093239208, 730200647434141436696, -32364379471470895420, -3928675440666890628, 74717731236575856, 15555437379829776, -66951103586796, -44629741473460, -205848958744, 99317948808, 1073881016, -204476369]
theorem boundaryAtOne : W 1 ≤ 0.114749728 := by
  have h := rowClosure 28 boundaryRow (by decide) (by decide +kernel) (u := 0) (by norm_num)
  norm_num [boundaryRow,zval,unitScale] at h
  linarith
def riseBound := 2*(max (W 1) 0 + ∫ t in (1:ℝ)..radius, max (deriv W t) 0)
theorem riseEstimate : riseBound ≤ 0.2401 := by
  have h := Finset.sum_le_sum (s := range 135) (fun j hj => (allNorms (28+j) (by have := mem_range.mp hj; omega)).rise)
  have hr : (∑ j ∈ range 135, riseCap (28+j)) ≤ 5299/10^6 := by decide +kernel
  have hcast := (Rat.cast_le (K := ℝ)).mpr hr
  push_cast at hcast
  have hw := max_le boundaryAtOne (by norm_num : (0:ℝ) ≤ 0.114749728)
  rw [riseBound,riseSum]
  linarith
end SplineGap
