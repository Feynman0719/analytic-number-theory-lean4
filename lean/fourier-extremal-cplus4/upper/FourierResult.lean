import Mathlib.Analysis.Real.Pi.Bounds
import MassSum
import CertifiedTail
import Extremal
import MassBlock0
import MassBlock1
import MassBlock2
import MassBlock3
import MassBlock4
import MassBlock5
import MassBlock6
import MassBlock7
import MassBlock8
import MassBlock9
import MassBlock10
import MassBlock11
import MassBlock12
import MassBlock13
import MassBlock14
import MassBlock15
import MassBlock16
import MassBlock17
import MassBlock18
import MassBlock19
import MassBlock20
import MassBlock21
import MassBlock22
import MassBlock23
open Finset Real
noncomputable section
namespace SplineGap
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
private def lowList : List ℤ := [53032151862122760358688824346414, 66774194502168521, 37609951787751916468364728279192, 65815830153144674, 16517503242638744088579366941266, 61741360582149778, 2572778131924518927593825276180, 49957741763824630, 3696582117365887923681669932136, 41814897471190020, 1853439640835919736219777157811, 32271579523635131, 682360771339168373112990682144, 44898128330813527, 990678074007988462475173326900, 38537908194172869, 227186855873471275548933509141, 22394684466888883, 326370892937765341770748239009, 21153307550781381, 167576922899922294575594769278, 43361891316056125, 52365136475141959814769967093, 36108518324590275, 60640041291868807597453444046, 35798124571648923, 9843678941834640879458327079, 34750423743508032, 9591358582066029857353957248, 32020705198199085, 1514141656485179089759371797, 23620165318121101, 623864174420738459194878696, 32428527475912970, 207746867359958599696530812, 32261484297608173, 159467861833445004785922040, 34075632751610593, 82984674175541876709310759, 27845010411656645, 66710987293476671639096066, 25229776714687397, 10963430198966827116670540, 30118499356407545, 3675502091425225420827913, 30659620135639660, 1325709306906432206835597, 28886383111192938, 814138346002991202280143, 41253185386361279, 270932132264225238828901, 233362272289031335, 21999270277650287307907, 284342677350211898, 1591254637896367428481, 76376496630597931, 11217775941766358245519, 187514386746885117, 28854313640598536146377, 525015708124915687, 120009963217069330230775, 1220076221734549302, 58679758823231979316782, 2638119399926328995, 48151924139026779916744, 3361360017348077032, 15084113157145511280309, 694139375352835795, 25487554669563529641439, 1270730295441551591, 62560766763828097961391, 2259244226987499908, 24795264006253468554176, 1427154871729212412, 5051884183862297547556, 4155595675528789785, 678396798891947510198, 11028240449669112061, 1399969722613663464211, 17980794008307521075, 3311599199970051709121, 58971170788428819811, 2035894675644799547379, 73505353330293706540, 1643269148268466671284, 170861633014683408875, 94374290269528896578, 44998979503363639994, 481005482063877249866, 29311248415429527274, 1685599834992308513128, 131964981539268113627, 556326871369723701250, 126602823931737182463, 702757626563655247020, 186008830197754636825]
private def highList : List ℤ := [53032151862122760358688824346415, 66774194502168522, 37609951787751916468364728279193, 65815830153144675, 16517503242638744088579366941267, 61741360582149779, 2572778162894720444912482331711, 49957741763824631, 3696582117365887923681669932137, 41814897471190021, 1853439640835919736219777157812, 32271579523635132, 682360773273391914124674426599, 44898128330813528, 990678074007988462475173326901, 38537908194172870, 227186856639094748380539172972, 22394684466888884, 326370892937765341770748239010, 21153307550781382, 167576922899922294575594769279, 43361891316056126, 52365139001556477217033855699, 36108518324590276, 60640041291868807597453444047, 35798124571648924, 9843679253872180232681416441, 34750423743508033, 9591358582066029857353957249, 32020705198199086, 1514141699501136034302338522, 23620165318121102, 623864189162691072946719039, 32428527475912971, 207746867359958599696530813, 32261484297608174, 159467868031242489138093107, 34075632751610594, 82984674868055638422407314, 27845010411656646, 66710987293476671639096067, 25229776714687398, 10963430955869406403259925, 30118499356407546, 3675502093341717422019130, 30659620135639661, 1325709319533610384145095, 28886383111192939, 814138353213032822315003, 41253186863865245, 270932132264225238828902, 233362272820238325, 21999270321071984860442, 284342683672886835, 1591254862628000034834, 76376506141339397, 11217775965904037274783, 187514395681978490, 28854314005654258056093, 525015743919670322, 120009963217069330230776, 1220076273770186229, 58679758835014757280602, 2638119517060814671, 48151925280861811576565, 3361360103679546974, 15084113245187597938714, 694139409497927814, 25487556291410588984698, 1270730311302281711, 62560766763828097961392, 2259244231949812785, 24795264538787260323807, 1427155051328290078, 5051884183862297547557, 4155595688168605432, 678396871966566660905, 11028241151083069226, 1399969749867546541094, 17980794008307521076, 3311599199970051709122, 58971171647158251947, 2035894675702821588873, 73505353478074072274, 1643269148268466671285, 170861633014683408876, 94374293795173532349, 44998979781562776913, 481005483982714003486, 29311250675186352886, 1685599834992308513129, 131964982125152177700, 556326895947464778810, 126602824759323144399, 702757626563655247021, 186008837422856539317]
private def low (i : ℕ) : ℚ := ((lowList[i]?.getD 0:ℤ):ℚ)/10^30-1/10^33
private def high (i : ℕ) : ℚ := ((highList[i]?.getD 0:ℤ):ℚ)/10^30+1/10^33
def massHigh : ℝ := 78126305365515662170 / 10^20
theorem certifiedMass : 0.781263 ≤ M ∧ M ≤ massHigh := by
  have hb (j : ℕ) (hj : j<48) : ((low (2*j)+low (2*j+1):ℚ):ℝ) ≤ patchMass j false + patchMass j true ∧ patchMass j false + patchMass j true ≤ ((high (2*j)+high (2*j+1):ℚ):ℝ) := by
    interval_cases j
    · have a := massBound0
      have b := massBound1
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound2
      have b := massBound3
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound4
      have b := massBound5
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound6
      have b := massBound7
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound8
      have b := massBound9
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound10
      have b := massBound11
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound12
      have b := massBound13
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound14
      have b := massBound15
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound16
      have b := massBound17
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound18
      have b := massBound19
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound20
      have b := massBound21
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound22
      have b := massBound23
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound24
      have b := massBound25
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound26
      have b := massBound27
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound28
      have b := massBound29
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound30
      have b := massBound31
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound32
      have b := massBound33
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound34
      have b := massBound35
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound36
      have b := massBound37
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound38
      have b := massBound39
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound40
      have b := massBound41
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound42
      have b := massBound43
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound44
      have b := massBound45
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound46
      have b := massBound47
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound48
      have b := massBound49
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound50
      have b := massBound51
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound52
      have b := massBound53
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound54
      have b := massBound55
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound56
      have b := massBound57
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound58
      have b := massBound59
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound60
      have b := massBound61
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound62
      have b := massBound63
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound64
      have b := massBound65
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound66
      have b := massBound67
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound68
      have b := massBound69
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound70
      have b := massBound71
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound72
      have b := massBound73
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound74
      have b := massBound75
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound76
      have b := massBound77
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound78
      have b := massBound79
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound80
      have b := massBound81
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound82
      have b := massBound83
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound84
      have b := massBound85
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound86
      have b := massBound87
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound88
      have b := massBound89
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound90
      have b := massBound91
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound92
      have b := massBound93
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · have a := massBound94
      have b := massBound95
      norm_num [low,high,lowList,highList] at a b ⊢
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
  have hl := Finset.sum_le_sum (s := range 48) (fun j hj => (hb j (mem_range.mp hj)).1)
  have hu := Finset.sum_le_sum (s := range 48) (fun j hj => (hb j (mem_range.mp hj)).2)
  rw [←massPatchSum] at hl hu
  have hlq : (781263/10^6:ℚ) * (314159265358979323847/10^20) * 48 ≤ ∑ j ∈ range 48, (low (2*j) + low (2*j+1)) := by decide +kernel
  have huq : (∑ j ∈ range 48, (high (2*j) + high (2*j+1))) ≤ (78126305365515662170/10^20:ℚ) * (314159265358979323846/10^20) * 48 := by decide +kernel
  have hlr := (Rat.cast_le (K := ℝ)).mpr hlq
  have hur := (Rat.cast_le (K := ℝ)).mpr huq
  push_cast at hlr hur hl hu
  constructor
  · have prod := (mul_le_mul_of_nonneg_left Real.pi_lt_d20.le (by norm_num : (0:ℝ) ≤ 781263/10^6))
    apply le_of_mul_le_mul_right (a := π*48) _ (by positivity)
    linarith only [hlr,hl,prod]
  · unfold massHigh
    have prod := (mul_le_mul_of_nonneg_left Real.pi_gt_d20.le (by norm_num : (0:ℝ) ≤ 78126305365515662170/10^20))
    apply le_of_mul_le_mul_right (a := π*48) _ (by positivity)
    linarith only [hur,hu,prod]
theorem strictQuotient : M / K < c := by
  have hm := certifiedMass.2
  obtain ⟨hk,hpos⟩ := certifiedK
  have h : massHigh < c*kLo := by norm_num [massHigh,c,kLo,fZero,tHi]
  exact (div_lt_iff₀ hpos).2 (hm.trans_lt (h.trans_le (mul_le_mul_of_nonneg_left hk (by norm_num [c]))))
theorem unconditional : 1/Cplus4 < 8510511196544499/10^16 :=
  (inverseBound certifiedK.2).trans_lt strictQuotient
end SplineGap
