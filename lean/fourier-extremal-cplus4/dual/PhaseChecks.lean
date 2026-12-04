import PhaseStripe0
import PhaseStripe2048
import PhaseStripe4096
import PhaseStripe6144
import PhaseStripe8192
import PhaseStripe10240
import PhaseStripe12288
import PhaseStripe14336
import PhaseStripe16384
import PhaseStripe18432
import PhaseStripe20480
import PhaseStripe22528
import PhaseStripe24576
import PhaseStripe26624
import PhaseStripe28672
import PhaseStripe30720
import PhaseStripe32768
import PhaseStripe34816
import PhaseStripe36864
import PhaseStripe38912
import PhaseStripe40960
import PhaseStripe43008
import PhaseStripe45056
import PhaseStripe47104
import PhaseStripe49152
import PhaseStripe51200
import PhaseStripe53248
import PhaseStripe55296
import PhaseStripe57344
import PhaseStripe59392
import PhaseStripe61440
import PhaseStripe63488
import PhaseStripe65536
import PhaseStripe67584
import PhaseStripe69632
import PhaseStripe71680
import PhaseStripe73728
import PhaseStripe75776
import PhaseStripe77824
import PhaseStripe79872
import PhaseStripe81920
import PhaseStripe83968
import PhaseStripe86016
import PhaseStripe88064
import PhaseStripe90112
import PhaseStripe92160
import PhaseStripe94208
import PhaseStripe96256
import PhaseStripe98304
import PhaseStripe100352
import PhaseStripe102400
import PhaseStripe104448
import PhaseStripe106496
import PhaseStripe108544
import PhaseStripe110592
import PhaseStripe112640
import PhaseStripe114688
import PhaseStripe116736
import PhaseStripe118784
import PhaseStripe120832
import PhaseStripe122880
import PhaseStripe124928
import PhaseStripe126976
import PhaseStripe129024
import PhaseStripe131072
import PhaseStripe133120
import PhaseStripe135168
import PhaseStripe137216
import PhaseStripe139264
import PhaseStripe141312
import PhaseStripe143360
import PhaseStripe145408
import PhaseStripe147456
import PhaseStripe149504
import PhaseStripe151552
import PhaseStripe153600
import PhaseStripe155648
import PhaseStripe157696
import PhaseStripe159744
import PhaseStripe161792
import PhaseStripe163840
import PhaseStripe165888
import PhaseStripe167936
import PhaseStripe169984
import PhaseStripe172032
import PhaseStripe174080
import PhaseStripe176128
import PhaseStripe178176
import PhaseStripe180224
import PhaseStripe182272
import PhaseStripe184320
import PhaseStripe186368
import PhaseStripe188416
import PhaseStripe190464
import PhaseStripe192512
import PhaseStripe194560
import PhaseStripe196608
import PhaseStripe198656
import PhaseStripe200704
import PhaseStripe202752
import PhaseStripe204800
import PhaseStripe206848
import PhaseStripe208896
import PhaseStripe210944
import PhaseStripe212992
import PhaseStripe215040
import PhaseStripe217088
import PhaseStripe219136
import PhaseStripe221184
import PhaseStripe223232
import PhaseStripe225280
import PhaseStripe227328
import PhaseStripe229376
import PhaseStripe231424
import PhaseStripe233472
import PhaseStripe235520
import PhaseStripe237568
import PhaseStripe239616
import PhaseStripe241664
import PhaseStripe243712
import PhaseStripe245760
import PhaseStripe247808
import PhaseStripe249856
import PhaseStripe251904
import PhaseStripe253952
import PhaseStripe256000
import PhaseStripe258048
import PhaseStripe260096
namespace SplineGap.Dual.Witness
private theorem seg0_4096 : ∀ j, 0≤j → j<4096 → phaseCheck j=true :=
  joinRuns (i:=0) (a:=2048) (b:=2048) phaseStripe0 phaseStripe2048
private theorem seg4096_8192 : ∀ j, 4096≤j → j<8192 → phaseCheck j=true :=
  joinRuns (i:=4096) (a:=2048) (b:=2048) phaseStripe4096 phaseStripe6144
private theorem seg8192_12288 : ∀ j, 8192≤j → j<12288 → phaseCheck j=true :=
  joinRuns (i:=8192) (a:=2048) (b:=2048) phaseStripe8192 phaseStripe10240
private theorem seg12288_16384 : ∀ j, 12288≤j → j<16384 → phaseCheck j=true :=
  joinRuns (i:=12288) (a:=2048) (b:=2048) phaseStripe12288 phaseStripe14336
private theorem seg16384_20480 : ∀ j, 16384≤j → j<20480 → phaseCheck j=true :=
  joinRuns (i:=16384) (a:=2048) (b:=2048) phaseStripe16384 phaseStripe18432
private theorem seg20480_24576 : ∀ j, 20480≤j → j<24576 → phaseCheck j=true :=
  joinRuns (i:=20480) (a:=2048) (b:=2048) phaseStripe20480 phaseStripe22528
private theorem seg24576_28672 : ∀ j, 24576≤j → j<28672 → phaseCheck j=true :=
  joinRuns (i:=24576) (a:=2048) (b:=2048) phaseStripe24576 phaseStripe26624
private theorem seg28672_32768 : ∀ j, 28672≤j → j<32768 → phaseCheck j=true :=
  joinRuns (i:=28672) (a:=2048) (b:=2048) phaseStripe28672 phaseStripe30720
private theorem seg32768_36864 : ∀ j, 32768≤j → j<36864 → phaseCheck j=true :=
  joinRuns (i:=32768) (a:=2048) (b:=2048) phaseStripe32768 phaseStripe34816
private theorem seg36864_40960 : ∀ j, 36864≤j → j<40960 → phaseCheck j=true :=
  joinRuns (i:=36864) (a:=2048) (b:=2048) phaseStripe36864 phaseStripe38912
private theorem seg40960_45056 : ∀ j, 40960≤j → j<45056 → phaseCheck j=true :=
  joinRuns (i:=40960) (a:=2048) (b:=2048) phaseStripe40960 phaseStripe43008
private theorem seg45056_49152 : ∀ j, 45056≤j → j<49152 → phaseCheck j=true :=
  joinRuns (i:=45056) (a:=2048) (b:=2048) phaseStripe45056 phaseStripe47104
private theorem seg49152_53248 : ∀ j, 49152≤j → j<53248 → phaseCheck j=true :=
  joinRuns (i:=49152) (a:=2048) (b:=2048) phaseStripe49152 phaseStripe51200
private theorem seg53248_57344 : ∀ j, 53248≤j → j<57344 → phaseCheck j=true :=
  joinRuns (i:=53248) (a:=2048) (b:=2048) phaseStripe53248 phaseStripe55296
private theorem seg57344_61440 : ∀ j, 57344≤j → j<61440 → phaseCheck j=true :=
  joinRuns (i:=57344) (a:=2048) (b:=2048) phaseStripe57344 phaseStripe59392
private theorem seg61440_65536 : ∀ j, 61440≤j → j<65536 → phaseCheck j=true :=
  joinRuns (i:=61440) (a:=2048) (b:=2048) phaseStripe61440 phaseStripe63488
private theorem seg65536_69632 : ∀ j, 65536≤j → j<69632 → phaseCheck j=true :=
  joinRuns (i:=65536) (a:=2048) (b:=2048) phaseStripe65536 phaseStripe67584
private theorem seg69632_73728 : ∀ j, 69632≤j → j<73728 → phaseCheck j=true :=
  joinRuns (i:=69632) (a:=2048) (b:=2048) phaseStripe69632 phaseStripe71680
private theorem seg73728_77824 : ∀ j, 73728≤j → j<77824 → phaseCheck j=true :=
  joinRuns (i:=73728) (a:=2048) (b:=2048) phaseStripe73728 phaseStripe75776
private theorem seg77824_81920 : ∀ j, 77824≤j → j<81920 → phaseCheck j=true :=
  joinRuns (i:=77824) (a:=2048) (b:=2048) phaseStripe77824 phaseStripe79872
private theorem seg81920_86016 : ∀ j, 81920≤j → j<86016 → phaseCheck j=true :=
  joinRuns (i:=81920) (a:=2048) (b:=2048) phaseStripe81920 phaseStripe83968
private theorem seg86016_90112 : ∀ j, 86016≤j → j<90112 → phaseCheck j=true :=
  joinRuns (i:=86016) (a:=2048) (b:=2048) phaseStripe86016 phaseStripe88064
private theorem seg90112_94208 : ∀ j, 90112≤j → j<94208 → phaseCheck j=true :=
  joinRuns (i:=90112) (a:=2048) (b:=2048) phaseStripe90112 phaseStripe92160
private theorem seg94208_98304 : ∀ j, 94208≤j → j<98304 → phaseCheck j=true :=
  joinRuns (i:=94208) (a:=2048) (b:=2048) phaseStripe94208 phaseStripe96256
private theorem seg98304_102400 : ∀ j, 98304≤j → j<102400 → phaseCheck j=true :=
  joinRuns (i:=98304) (a:=2048) (b:=2048) phaseStripe98304 phaseStripe100352
private theorem seg102400_106496 : ∀ j, 102400≤j → j<106496 → phaseCheck j=true :=
  joinRuns (i:=102400) (a:=2048) (b:=2048) phaseStripe102400 phaseStripe104448
private theorem seg106496_110592 : ∀ j, 106496≤j → j<110592 → phaseCheck j=true :=
  joinRuns (i:=106496) (a:=2048) (b:=2048) phaseStripe106496 phaseStripe108544
private theorem seg110592_114688 : ∀ j, 110592≤j → j<114688 → phaseCheck j=true :=
  joinRuns (i:=110592) (a:=2048) (b:=2048) phaseStripe110592 phaseStripe112640
private theorem seg114688_118784 : ∀ j, 114688≤j → j<118784 → phaseCheck j=true :=
  joinRuns (i:=114688) (a:=2048) (b:=2048) phaseStripe114688 phaseStripe116736
private theorem seg118784_122880 : ∀ j, 118784≤j → j<122880 → phaseCheck j=true :=
  joinRuns (i:=118784) (a:=2048) (b:=2048) phaseStripe118784 phaseStripe120832
private theorem seg122880_126976 : ∀ j, 122880≤j → j<126976 → phaseCheck j=true :=
  joinRuns (i:=122880) (a:=2048) (b:=2048) phaseStripe122880 phaseStripe124928
private theorem seg126976_131072 : ∀ j, 126976≤j → j<131072 → phaseCheck j=true :=
  joinRuns (i:=126976) (a:=2048) (b:=2048) phaseStripe126976 phaseStripe129024
private theorem seg131072_135168 : ∀ j, 131072≤j → j<135168 → phaseCheck j=true :=
  joinRuns (i:=131072) (a:=2048) (b:=2048) phaseStripe131072 phaseStripe133120
private theorem seg135168_139264 : ∀ j, 135168≤j → j<139264 → phaseCheck j=true :=
  joinRuns (i:=135168) (a:=2048) (b:=2048) phaseStripe135168 phaseStripe137216
private theorem seg139264_143360 : ∀ j, 139264≤j → j<143360 → phaseCheck j=true :=
  joinRuns (i:=139264) (a:=2048) (b:=2048) phaseStripe139264 phaseStripe141312
private theorem seg143360_147456 : ∀ j, 143360≤j → j<147456 → phaseCheck j=true :=
  joinRuns (i:=143360) (a:=2048) (b:=2048) phaseStripe143360 phaseStripe145408
private theorem seg147456_151552 : ∀ j, 147456≤j → j<151552 → phaseCheck j=true :=
  joinRuns (i:=147456) (a:=2048) (b:=2048) phaseStripe147456 phaseStripe149504
private theorem seg151552_155648 : ∀ j, 151552≤j → j<155648 → phaseCheck j=true :=
  joinRuns (i:=151552) (a:=2048) (b:=2048) phaseStripe151552 phaseStripe153600
private theorem seg155648_159744 : ∀ j, 155648≤j → j<159744 → phaseCheck j=true :=
  joinRuns (i:=155648) (a:=2048) (b:=2048) phaseStripe155648 phaseStripe157696
private theorem seg159744_163840 : ∀ j, 159744≤j → j<163840 → phaseCheck j=true :=
  joinRuns (i:=159744) (a:=2048) (b:=2048) phaseStripe159744 phaseStripe161792
private theorem seg163840_167936 : ∀ j, 163840≤j → j<167936 → phaseCheck j=true :=
  joinRuns (i:=163840) (a:=2048) (b:=2048) phaseStripe163840 phaseStripe165888
private theorem seg167936_172032 : ∀ j, 167936≤j → j<172032 → phaseCheck j=true :=
  joinRuns (i:=167936) (a:=2048) (b:=2048) phaseStripe167936 phaseStripe169984
private theorem seg172032_176128 : ∀ j, 172032≤j → j<176128 → phaseCheck j=true :=
  joinRuns (i:=172032) (a:=2048) (b:=2048) phaseStripe172032 phaseStripe174080
private theorem seg176128_180224 : ∀ j, 176128≤j → j<180224 → phaseCheck j=true :=
  joinRuns (i:=176128) (a:=2048) (b:=2048) phaseStripe176128 phaseStripe178176
private theorem seg180224_184320 : ∀ j, 180224≤j → j<184320 → phaseCheck j=true :=
  joinRuns (i:=180224) (a:=2048) (b:=2048) phaseStripe180224 phaseStripe182272
private theorem seg184320_188416 : ∀ j, 184320≤j → j<188416 → phaseCheck j=true :=
  joinRuns (i:=184320) (a:=2048) (b:=2048) phaseStripe184320 phaseStripe186368
private theorem seg188416_192512 : ∀ j, 188416≤j → j<192512 → phaseCheck j=true :=
  joinRuns (i:=188416) (a:=2048) (b:=2048) phaseStripe188416 phaseStripe190464
private theorem seg192512_196608 : ∀ j, 192512≤j → j<196608 → phaseCheck j=true :=
  joinRuns (i:=192512) (a:=2048) (b:=2048) phaseStripe192512 phaseStripe194560
private theorem seg196608_200704 : ∀ j, 196608≤j → j<200704 → phaseCheck j=true :=
  joinRuns (i:=196608) (a:=2048) (b:=2048) phaseStripe196608 phaseStripe198656
private theorem seg200704_204800 : ∀ j, 200704≤j → j<204800 → phaseCheck j=true :=
  joinRuns (i:=200704) (a:=2048) (b:=2048) phaseStripe200704 phaseStripe202752
private theorem seg204800_208896 : ∀ j, 204800≤j → j<208896 → phaseCheck j=true :=
  joinRuns (i:=204800) (a:=2048) (b:=2048) phaseStripe204800 phaseStripe206848
private theorem seg208896_212992 : ∀ j, 208896≤j → j<212992 → phaseCheck j=true :=
  joinRuns (i:=208896) (a:=2048) (b:=2048) phaseStripe208896 phaseStripe210944
private theorem seg212992_217088 : ∀ j, 212992≤j → j<217088 → phaseCheck j=true :=
  joinRuns (i:=212992) (a:=2048) (b:=2048) phaseStripe212992 phaseStripe215040
private theorem seg217088_221184 : ∀ j, 217088≤j → j<221184 → phaseCheck j=true :=
  joinRuns (i:=217088) (a:=2048) (b:=2048) phaseStripe217088 phaseStripe219136
private theorem seg221184_225280 : ∀ j, 221184≤j → j<225280 → phaseCheck j=true :=
  joinRuns (i:=221184) (a:=2048) (b:=2048) phaseStripe221184 phaseStripe223232
private theorem seg225280_229376 : ∀ j, 225280≤j → j<229376 → phaseCheck j=true :=
  joinRuns (i:=225280) (a:=2048) (b:=2048) phaseStripe225280 phaseStripe227328
private theorem seg229376_233472 : ∀ j, 229376≤j → j<233472 → phaseCheck j=true :=
  joinRuns (i:=229376) (a:=2048) (b:=2048) phaseStripe229376 phaseStripe231424
private theorem seg233472_237568 : ∀ j, 233472≤j → j<237568 → phaseCheck j=true :=
  joinRuns (i:=233472) (a:=2048) (b:=2048) phaseStripe233472 phaseStripe235520
private theorem seg237568_241664 : ∀ j, 237568≤j → j<241664 → phaseCheck j=true :=
  joinRuns (i:=237568) (a:=2048) (b:=2048) phaseStripe237568 phaseStripe239616
private theorem seg241664_245760 : ∀ j, 241664≤j → j<245760 → phaseCheck j=true :=
  joinRuns (i:=241664) (a:=2048) (b:=2048) phaseStripe241664 phaseStripe243712
private theorem seg245760_249856 : ∀ j, 245760≤j → j<249856 → phaseCheck j=true :=
  joinRuns (i:=245760) (a:=2048) (b:=2048) phaseStripe245760 phaseStripe247808
private theorem seg249856_253952 : ∀ j, 249856≤j → j<253952 → phaseCheck j=true :=
  joinRuns (i:=249856) (a:=2048) (b:=2048) phaseStripe249856 phaseStripe251904
private theorem seg253952_258048 : ∀ j, 253952≤j → j<258048 → phaseCheck j=true :=
  joinRuns (i:=253952) (a:=2048) (b:=2048) phaseStripe253952 phaseStripe256000
private theorem seg258048_262144 : ∀ j, 258048≤j → j<262144 → phaseCheck j=true :=
  joinRuns (i:=258048) (a:=2048) (b:=2048) phaseStripe258048 phaseStripe260096
private theorem seg0_8192 : ∀ j, 0≤j → j<8192 → phaseCheck j=true :=
  joinRuns (i:=0) (a:=4096) (b:=4096) seg0_4096 seg4096_8192
private theorem seg8192_16384 : ∀ j, 8192≤j → j<16384 → phaseCheck j=true :=
  joinRuns (i:=8192) (a:=4096) (b:=4096) seg8192_12288 seg12288_16384
private theorem seg16384_24576 : ∀ j, 16384≤j → j<24576 → phaseCheck j=true :=
  joinRuns (i:=16384) (a:=4096) (b:=4096) seg16384_20480 seg20480_24576
private theorem seg24576_32768 : ∀ j, 24576≤j → j<32768 → phaseCheck j=true :=
  joinRuns (i:=24576) (a:=4096) (b:=4096) seg24576_28672 seg28672_32768
private theorem seg32768_40960 : ∀ j, 32768≤j → j<40960 → phaseCheck j=true :=
  joinRuns (i:=32768) (a:=4096) (b:=4096) seg32768_36864 seg36864_40960
private theorem seg40960_49152 : ∀ j, 40960≤j → j<49152 → phaseCheck j=true :=
  joinRuns (i:=40960) (a:=4096) (b:=4096) seg40960_45056 seg45056_49152
private theorem seg49152_57344 : ∀ j, 49152≤j → j<57344 → phaseCheck j=true :=
  joinRuns (i:=49152) (a:=4096) (b:=4096) seg49152_53248 seg53248_57344
private theorem seg57344_65536 : ∀ j, 57344≤j → j<65536 → phaseCheck j=true :=
  joinRuns (i:=57344) (a:=4096) (b:=4096) seg57344_61440 seg61440_65536
private theorem seg65536_73728 : ∀ j, 65536≤j → j<73728 → phaseCheck j=true :=
  joinRuns (i:=65536) (a:=4096) (b:=4096) seg65536_69632 seg69632_73728
private theorem seg73728_81920 : ∀ j, 73728≤j → j<81920 → phaseCheck j=true :=
  joinRuns (i:=73728) (a:=4096) (b:=4096) seg73728_77824 seg77824_81920
private theorem seg81920_90112 : ∀ j, 81920≤j → j<90112 → phaseCheck j=true :=
  joinRuns (i:=81920) (a:=4096) (b:=4096) seg81920_86016 seg86016_90112
private theorem seg90112_98304 : ∀ j, 90112≤j → j<98304 → phaseCheck j=true :=
  joinRuns (i:=90112) (a:=4096) (b:=4096) seg90112_94208 seg94208_98304
private theorem seg98304_106496 : ∀ j, 98304≤j → j<106496 → phaseCheck j=true :=
  joinRuns (i:=98304) (a:=4096) (b:=4096) seg98304_102400 seg102400_106496
private theorem seg106496_114688 : ∀ j, 106496≤j → j<114688 → phaseCheck j=true :=
  joinRuns (i:=106496) (a:=4096) (b:=4096) seg106496_110592 seg110592_114688
private theorem seg114688_122880 : ∀ j, 114688≤j → j<122880 → phaseCheck j=true :=
  joinRuns (i:=114688) (a:=4096) (b:=4096) seg114688_118784 seg118784_122880
private theorem seg122880_131072 : ∀ j, 122880≤j → j<131072 → phaseCheck j=true :=
  joinRuns (i:=122880) (a:=4096) (b:=4096) seg122880_126976 seg126976_131072
private theorem seg131072_139264 : ∀ j, 131072≤j → j<139264 → phaseCheck j=true :=
  joinRuns (i:=131072) (a:=4096) (b:=4096) seg131072_135168 seg135168_139264
private theorem seg139264_147456 : ∀ j, 139264≤j → j<147456 → phaseCheck j=true :=
  joinRuns (i:=139264) (a:=4096) (b:=4096) seg139264_143360 seg143360_147456
private theorem seg147456_155648 : ∀ j, 147456≤j → j<155648 → phaseCheck j=true :=
  joinRuns (i:=147456) (a:=4096) (b:=4096) seg147456_151552 seg151552_155648
private theorem seg155648_163840 : ∀ j, 155648≤j → j<163840 → phaseCheck j=true :=
  joinRuns (i:=155648) (a:=4096) (b:=4096) seg155648_159744 seg159744_163840
private theorem seg163840_172032 : ∀ j, 163840≤j → j<172032 → phaseCheck j=true :=
  joinRuns (i:=163840) (a:=4096) (b:=4096) seg163840_167936 seg167936_172032
private theorem seg172032_180224 : ∀ j, 172032≤j → j<180224 → phaseCheck j=true :=
  joinRuns (i:=172032) (a:=4096) (b:=4096) seg172032_176128 seg176128_180224
private theorem seg180224_188416 : ∀ j, 180224≤j → j<188416 → phaseCheck j=true :=
  joinRuns (i:=180224) (a:=4096) (b:=4096) seg180224_184320 seg184320_188416
private theorem seg188416_196608 : ∀ j, 188416≤j → j<196608 → phaseCheck j=true :=
  joinRuns (i:=188416) (a:=4096) (b:=4096) seg188416_192512 seg192512_196608
private theorem seg196608_204800 : ∀ j, 196608≤j → j<204800 → phaseCheck j=true :=
  joinRuns (i:=196608) (a:=4096) (b:=4096) seg196608_200704 seg200704_204800
private theorem seg204800_212992 : ∀ j, 204800≤j → j<212992 → phaseCheck j=true :=
  joinRuns (i:=204800) (a:=4096) (b:=4096) seg204800_208896 seg208896_212992
private theorem seg212992_221184 : ∀ j, 212992≤j → j<221184 → phaseCheck j=true :=
  joinRuns (i:=212992) (a:=4096) (b:=4096) seg212992_217088 seg217088_221184
private theorem seg221184_229376 : ∀ j, 221184≤j → j<229376 → phaseCheck j=true :=
  joinRuns (i:=221184) (a:=4096) (b:=4096) seg221184_225280 seg225280_229376
private theorem seg229376_237568 : ∀ j, 229376≤j → j<237568 → phaseCheck j=true :=
  joinRuns (i:=229376) (a:=4096) (b:=4096) seg229376_233472 seg233472_237568
private theorem seg237568_245760 : ∀ j, 237568≤j → j<245760 → phaseCheck j=true :=
  joinRuns (i:=237568) (a:=4096) (b:=4096) seg237568_241664 seg241664_245760
private theorem seg245760_253952 : ∀ j, 245760≤j → j<253952 → phaseCheck j=true :=
  joinRuns (i:=245760) (a:=4096) (b:=4096) seg245760_249856 seg249856_253952
private theorem seg253952_262144 : ∀ j, 253952≤j → j<262144 → phaseCheck j=true :=
  joinRuns (i:=253952) (a:=4096) (b:=4096) seg253952_258048 seg258048_262144
private theorem seg0_16384 : ∀ j, 0≤j → j<16384 → phaseCheck j=true :=
  joinRuns (i:=0) (a:=8192) (b:=8192) seg0_8192 seg8192_16384
private theorem seg16384_32768 : ∀ j, 16384≤j → j<32768 → phaseCheck j=true :=
  joinRuns (i:=16384) (a:=8192) (b:=8192) seg16384_24576 seg24576_32768
private theorem seg32768_49152 : ∀ j, 32768≤j → j<49152 → phaseCheck j=true :=
  joinRuns (i:=32768) (a:=8192) (b:=8192) seg32768_40960 seg40960_49152
private theorem seg49152_65536 : ∀ j, 49152≤j → j<65536 → phaseCheck j=true :=
  joinRuns (i:=49152) (a:=8192) (b:=8192) seg49152_57344 seg57344_65536
private theorem seg65536_81920 : ∀ j, 65536≤j → j<81920 → phaseCheck j=true :=
  joinRuns (i:=65536) (a:=8192) (b:=8192) seg65536_73728 seg73728_81920
private theorem seg81920_98304 : ∀ j, 81920≤j → j<98304 → phaseCheck j=true :=
  joinRuns (i:=81920) (a:=8192) (b:=8192) seg81920_90112 seg90112_98304
private theorem seg98304_114688 : ∀ j, 98304≤j → j<114688 → phaseCheck j=true :=
  joinRuns (i:=98304) (a:=8192) (b:=8192) seg98304_106496 seg106496_114688
private theorem seg114688_131072 : ∀ j, 114688≤j → j<131072 → phaseCheck j=true :=
  joinRuns (i:=114688) (a:=8192) (b:=8192) seg114688_122880 seg122880_131072
private theorem seg131072_147456 : ∀ j, 131072≤j → j<147456 → phaseCheck j=true :=
  joinRuns (i:=131072) (a:=8192) (b:=8192) seg131072_139264 seg139264_147456
private theorem seg147456_163840 : ∀ j, 147456≤j → j<163840 → phaseCheck j=true :=
  joinRuns (i:=147456) (a:=8192) (b:=8192) seg147456_155648 seg155648_163840
private theorem seg163840_180224 : ∀ j, 163840≤j → j<180224 → phaseCheck j=true :=
  joinRuns (i:=163840) (a:=8192) (b:=8192) seg163840_172032 seg172032_180224
private theorem seg180224_196608 : ∀ j, 180224≤j → j<196608 → phaseCheck j=true :=
  joinRuns (i:=180224) (a:=8192) (b:=8192) seg180224_188416 seg188416_196608
private theorem seg196608_212992 : ∀ j, 196608≤j → j<212992 → phaseCheck j=true :=
  joinRuns (i:=196608) (a:=8192) (b:=8192) seg196608_204800 seg204800_212992
private theorem seg212992_229376 : ∀ j, 212992≤j → j<229376 → phaseCheck j=true :=
  joinRuns (i:=212992) (a:=8192) (b:=8192) seg212992_221184 seg221184_229376
private theorem seg229376_245760 : ∀ j, 229376≤j → j<245760 → phaseCheck j=true :=
  joinRuns (i:=229376) (a:=8192) (b:=8192) seg229376_237568 seg237568_245760
private theorem seg245760_262144 : ∀ j, 245760≤j → j<262144 → phaseCheck j=true :=
  joinRuns (i:=245760) (a:=8192) (b:=8192) seg245760_253952 seg253952_262144
private theorem seg0_32768 : ∀ j, 0≤j → j<32768 → phaseCheck j=true :=
  joinRuns (i:=0) (a:=16384) (b:=16384) seg0_16384 seg16384_32768
private theorem seg32768_65536 : ∀ j, 32768≤j → j<65536 → phaseCheck j=true :=
  joinRuns (i:=32768) (a:=16384) (b:=16384) seg32768_49152 seg49152_65536
private theorem seg65536_98304 : ∀ j, 65536≤j → j<98304 → phaseCheck j=true :=
  joinRuns (i:=65536) (a:=16384) (b:=16384) seg65536_81920 seg81920_98304
private theorem seg98304_131072 : ∀ j, 98304≤j → j<131072 → phaseCheck j=true :=
  joinRuns (i:=98304) (a:=16384) (b:=16384) seg98304_114688 seg114688_131072
private theorem seg131072_163840 : ∀ j, 131072≤j → j<163840 → phaseCheck j=true :=
  joinRuns (i:=131072) (a:=16384) (b:=16384) seg131072_147456 seg147456_163840
private theorem seg163840_196608 : ∀ j, 163840≤j → j<196608 → phaseCheck j=true :=
  joinRuns (i:=163840) (a:=16384) (b:=16384) seg163840_180224 seg180224_196608
private theorem seg196608_229376 : ∀ j, 196608≤j → j<229376 → phaseCheck j=true :=
  joinRuns (i:=196608) (a:=16384) (b:=16384) seg196608_212992 seg212992_229376
private theorem seg229376_262144 : ∀ j, 229376≤j → j<262144 → phaseCheck j=true :=
  joinRuns (i:=229376) (a:=16384) (b:=16384) seg229376_245760 seg245760_262144
private theorem seg0_65536 : ∀ j, 0≤j → j<65536 → phaseCheck j=true :=
  joinRuns (i:=0) (a:=32768) (b:=32768) seg0_32768 seg32768_65536
private theorem seg65536_131072 : ∀ j, 65536≤j → j<131072 → phaseCheck j=true :=
  joinRuns (i:=65536) (a:=32768) (b:=32768) seg65536_98304 seg98304_131072
private theorem seg131072_196608 : ∀ j, 131072≤j → j<196608 → phaseCheck j=true :=
  joinRuns (i:=131072) (a:=32768) (b:=32768) seg131072_163840 seg163840_196608
private theorem seg196608_262144 : ∀ j, 196608≤j → j<262144 → phaseCheck j=true :=
  joinRuns (i:=196608) (a:=32768) (b:=32768) seg196608_229376 seg229376_262144
private theorem seg0_131072 : ∀ j, 0≤j → j<131072 → phaseCheck j=true :=
  joinRuns (i:=0) (a:=65536) (b:=65536) seg0_65536 seg65536_131072
private theorem seg131072_262144 : ∀ j, 131072≤j → j<262144 → phaseCheck j=true :=
  joinRuns (i:=131072) (a:=65536) (b:=65536) seg131072_196608 seg196608_262144
private theorem seg0_262144 : ∀ j, 0≤j → j<262144 → phaseCheck j=true :=
  joinRuns (i:=0) (a:=131072) (b:=131072) seg0_131072 seg131072_262144
theorem allPhaseChecks (i : ℕ) (h : i<262144) : phaseCheck i=true :=
  seg0_262144 i (Nat.zero_le _) h
end SplineGap.Dual.Witness
