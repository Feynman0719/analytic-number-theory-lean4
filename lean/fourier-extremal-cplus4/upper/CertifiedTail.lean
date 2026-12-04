import TailBlock0
import TailBlock1
import TailBlock2
import TailBlock3
import TailBlock4
import TailBlock5
import TailBlock6
import TailBlock7
import TailBlock8
namespace SplineGap
open Finset
private def caps : List ℕ := [62556731794193062661929535714285714286, 46156674398738533938261635714285714286, 32082980381905038590213950000000000000, 20532681330739968798902278571428571429, 11546890270860534139364185714285714286, 5008821435285376689816000000000000000, 803333800304442416789465238657654189, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17964532797446549527879108301807399, 9950321978628847922658295746736864, 0, 0, 0, 0, 0, 0, 0, 1021782219258939819937581378951452, 2376735320864821409292857142857143, 149558021885904451434082970060666, 0, 0, 0, 0, 0, 0, 269269885737715878825654899264589, 345283660552944078392857142857143, 10179287881465447146746277260161, 0, 0, 0, 0, 0, 32020936783491835911974459470872, 45261213142546094107142857142858, 2007596024918567471281278267717, 0, 0, 0, 321840793596888922077052762765, 6577775653502068657142857142858, 1791571672788471551565464253451, 0, 0, 0, 1417736262709493788368828206637, 3837600609980870371428571428572, 546154745167561185810112419287, 0, 0, 0, 240047769233943434998906980679, 1112410222382400015905537709286, 0, 0, 0, 0, 0, 0, 0, 0, 116263125306015099467958858893, 217300498412882423549442070595, 0, 0, 6096347291789735965706023978, 15560190640134827440042344192, 0, 0, 302708955014200901044589551, 1347909520436999501864003561, 0, 0, 79446927372339684946571987, 916571875596171428571428572, 1830484731488354214957397, 0, 126392598901869669765740147, 8484398458970137663993445, 0, 3281500667277821183662227, 20785317136303505978601854, 0, 392453850636449912258920, 9008506491816015505317110, 0, 0, 4400143928383160422367233, 2070848770220025135195886, 0, 224784316775711930318986, 0, 403943092591612814341, 214985908614435103096364, 0, 0, 207773157831205290052615, 286069816307142857142858, 183109508112380508007961, 0, 0, 0, 0, 0, 9469697206503935422209, 28654019828571428571429, 92929582785714285714286, 198440895464285714285715, 182809572285714285714286, 33304732605653691913920, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def cap (j : ℕ) : ℚ := ((caps[j]?.getD 0:ℕ):ℚ)/100000000000000/unitScale
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
theorem certifiedTail : T ≤ tHi := by
  have h (j : ℕ) (hj : j < 135) : tailCellMass (28+j) ≤ (cap j:ℝ) := by
    interval_cases j
    · exact tailBound28
    · exact tailBound29
    · exact tailBound30
    · exact tailBound31
    · exact tailBound32
    · exact tailBound33
    · exact tailBound34
    · exact tailBound35
    · exact tailBound36
    · exact tailBound37
    · exact tailBound38
    · exact tailBound39
    · exact tailBound40
    · exact tailBound41
    · exact tailBound42
    · exact tailBound43
    · exact tailBound44
    · exact tailBound45
    · exact tailBound46
    · exact tailBound47
    · exact tailBound48
    · exact tailBound49
    · exact tailBound50
    · exact tailBound51
    · exact tailBound52
    · exact tailBound53
    · exact tailBound54
    · exact tailBound55
    · exact tailBound56
    · exact tailBound57
    · exact tailBound58
    · exact tailBound59
    · exact tailBound60
    · exact tailBound61
    · exact tailBound62
    · exact tailBound63
    · exact tailBound64
    · exact tailBound65
    · exact tailBound66
    · exact tailBound67
    · exact tailBound68
    · exact tailBound69
    · exact tailBound70
    · exact tailBound71
    · exact tailBound72
    · exact tailBound73
    · exact tailBound74
    · exact tailBound75
    · exact tailBound76
    · exact tailBound77
    · exact tailBound78
    · exact tailBound79
    · exact tailBound80
    · exact tailBound81
    · exact tailBound82
    · exact tailBound83
    · exact tailBound84
    · exact tailBound85
    · exact tailBound86
    · exact tailBound87
    · exact tailBound88
    · exact tailBound89
    · exact tailBound90
    · exact tailBound91
    · exact tailBound92
    · exact tailBound93
    · exact tailBound94
    · exact tailBound95
    · exact tailBound96
    · exact tailBound97
    · exact tailBound98
    · exact tailBound99
    · exact tailBound100
    · exact tailBound101
    · exact tailBound102
    · exact tailBound103
    · exact tailBound104
    · exact tailBound105
    · exact tailBound106
    · exact tailBound107
    · exact tailBound108
    · exact tailBound109
    · exact tailBound110
    · exact tailBound111
    · exact tailBound112
    · exact tailBound113
    · exact tailBound114
    · exact tailBound115
    · exact tailBound116
    · exact tailBound117
    · exact tailBound118
    · exact tailBound119
    · exact tailBound120
    · exact tailBound121
    · exact tailBound122
    · exact tailBound123
    · exact tailBound124
    · exact tailBound125
    · exact tailBound126
    · exact tailBound127
    · exact tailBound128
    · exact tailBound129
    · exact tailBound130
    · exact tailBound131
    · exact tailBound132
    · exact tailBound133
    · exact tailBound134
    · exact tailBound135
    · exact tailBound136
    · exact tailBound137
    · exact tailBound138
    · exact tailBound139
    · exact tailBound140
    · exact tailBound141
    · exact tailBound142
    · exact tailBound143
    · exact tailBound144
    · exact tailBound145
    · exact tailBound146
    · exact tailBound147
    · exact tailBound148
    · exact tailBound149
    · exact tailBound150
    · exact tailBound151
    · exact tailBound152
    · exact tailBound153
    · exact tailBound154
    · exact tailBound155
    · exact tailBound156
    · exact tailBound157
    · exact tailBound158
    · exact tailBound159
    · exact tailBound160
    · exact tailBound161
    · exact tailBound162
  have hb := Finset.sum_le_sum (s := range 135) (fun j hj => h j (mem_range.mp hj))
  rw [tailFiniteSum]
  apply (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 1/14)).trans
  have hs : (1/14:ℚ) * (∑ j ∈ range 135, cap j) ≤ 2050055055083805114309670121439/100000000000000000000000000000000 := by decide +kernel
  unfold tHi
  simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_sum] using (Rat.cast_le (K := ℝ)).mpr hs
theorem certifiedK : kLo ≤ K ∧ 0 < K := by
  have h := certifiedTail
  have hp := quotientBounds.1
  rw [K,F_at_zero]
  unfold kLo at *
  constructor <;> linarith
end SplineGap
