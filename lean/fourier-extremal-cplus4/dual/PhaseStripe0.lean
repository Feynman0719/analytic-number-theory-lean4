import PhaseCoordinates
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SplineGap.Dual.Witness
private theorem leaf0 : ∀ j, 0≤j → j<32 → phaseCheck j=true :=
  runSound phaseCheck 0 32 (by decide +kernel)
private theorem leaf32 : ∀ j, 32≤j → j<64 → phaseCheck j=true :=
  runSound phaseCheck 32 32 (by decide +kernel)
private theorem leaf64 : ∀ j, 64≤j → j<96 → phaseCheck j=true :=
  runSound phaseCheck 64 32 (by decide +kernel)
private theorem leaf96 : ∀ j, 96≤j → j<128 → phaseCheck j=true :=
  runSound phaseCheck 96 32 (by decide +kernel)
private theorem leaf128 : ∀ j, 128≤j → j<160 → phaseCheck j=true :=
  runSound phaseCheck 128 32 (by decide +kernel)
private theorem leaf160 : ∀ j, 160≤j → j<192 → phaseCheck j=true :=
  runSound phaseCheck 160 32 (by decide +kernel)
private theorem leaf192 : ∀ j, 192≤j → j<224 → phaseCheck j=true :=
  runSound phaseCheck 192 32 (by decide +kernel)
private theorem leaf224 : ∀ j, 224≤j → j<256 → phaseCheck j=true :=
  runSound phaseCheck 224 32 (by decide +kernel)
private theorem leaf256 : ∀ j, 256≤j → j<288 → phaseCheck j=true :=
  runSound phaseCheck 256 32 (by decide +kernel)
private theorem leaf288 : ∀ j, 288≤j → j<320 → phaseCheck j=true :=
  runSound phaseCheck 288 32 (by decide +kernel)
private theorem leaf320 : ∀ j, 320≤j → j<352 → phaseCheck j=true :=
  runSound phaseCheck 320 32 (by decide +kernel)
private theorem leaf352 : ∀ j, 352≤j → j<384 → phaseCheck j=true :=
  runSound phaseCheck 352 32 (by decide +kernel)
private theorem leaf384 : ∀ j, 384≤j → j<416 → phaseCheck j=true :=
  runSound phaseCheck 384 32 (by decide +kernel)
private theorem leaf416 : ∀ j, 416≤j → j<448 → phaseCheck j=true :=
  runSound phaseCheck 416 32 (by decide +kernel)
private theorem leaf448 : ∀ j, 448≤j → j<480 → phaseCheck j=true :=
  runSound phaseCheck 448 32 (by decide +kernel)
private theorem leaf480 : ∀ j, 480≤j → j<512 → phaseCheck j=true :=
  runSound phaseCheck 480 32 (by decide +kernel)
private theorem leaf512 : ∀ j, 512≤j → j<544 → phaseCheck j=true :=
  runSound phaseCheck 512 32 (by decide +kernel)
private theorem leaf544 : ∀ j, 544≤j → j<576 → phaseCheck j=true :=
  runSound phaseCheck 544 32 (by decide +kernel)
private theorem leaf576 : ∀ j, 576≤j → j<608 → phaseCheck j=true :=
  runSound phaseCheck 576 32 (by decide +kernel)
private theorem leaf608 : ∀ j, 608≤j → j<640 → phaseCheck j=true :=
  runSound phaseCheck 608 32 (by decide +kernel)
private theorem leaf640 : ∀ j, 640≤j → j<672 → phaseCheck j=true :=
  runSound phaseCheck 640 32 (by decide +kernel)
private theorem leaf672 : ∀ j, 672≤j → j<704 → phaseCheck j=true :=
  runSound phaseCheck 672 32 (by decide +kernel)
private theorem leaf704 : ∀ j, 704≤j → j<736 → phaseCheck j=true :=
  runSound phaseCheck 704 32 (by decide +kernel)
private theorem leaf736 : ∀ j, 736≤j → j<768 → phaseCheck j=true :=
  runSound phaseCheck 736 32 (by decide +kernel)
private theorem leaf768 : ∀ j, 768≤j → j<800 → phaseCheck j=true :=
  runSound phaseCheck 768 32 (by decide +kernel)
private theorem leaf800 : ∀ j, 800≤j → j<832 → phaseCheck j=true :=
  runSound phaseCheck 800 32 (by decide +kernel)
private theorem leaf832 : ∀ j, 832≤j → j<864 → phaseCheck j=true :=
  runSound phaseCheck 832 32 (by decide +kernel)
private theorem leaf864 : ∀ j, 864≤j → j<896 → phaseCheck j=true :=
  runSound phaseCheck 864 32 (by decide +kernel)
private theorem leaf896 : ∀ j, 896≤j → j<928 → phaseCheck j=true :=
  runSound phaseCheck 896 32 (by decide +kernel)
private theorem leaf928 : ∀ j, 928≤j → j<960 → phaseCheck j=true :=
  runSound phaseCheck 928 32 (by decide +kernel)
private theorem leaf960 : ∀ j, 960≤j → j<992 → phaseCheck j=true :=
  runSound phaseCheck 960 32 (by decide +kernel)
private theorem leaf992 : ∀ j, 992≤j → j<1024 → phaseCheck j=true :=
  runSound phaseCheck 992 32 (by decide +kernel)
private theorem leaf1024 : ∀ j, 1024≤j → j<1056 → phaseCheck j=true :=
  runSound phaseCheck 1024 32 (by decide +kernel)
private theorem leaf1056 : ∀ j, 1056≤j → j<1088 → phaseCheck j=true :=
  runSound phaseCheck 1056 32 (by decide +kernel)
private theorem leaf1088 : ∀ j, 1088≤j → j<1120 → phaseCheck j=true :=
  runSound phaseCheck 1088 32 (by decide +kernel)
private theorem leaf1120 : ∀ j, 1120≤j → j<1152 → phaseCheck j=true :=
  runSound phaseCheck 1120 32 (by decide +kernel)
private theorem leaf1152 : ∀ j, 1152≤j → j<1184 → phaseCheck j=true :=
  runSound phaseCheck 1152 32 (by decide +kernel)
private theorem leaf1184 : ∀ j, 1184≤j → j<1216 → phaseCheck j=true :=
  runSound phaseCheck 1184 32 (by decide +kernel)
private theorem leaf1216 : ∀ j, 1216≤j → j<1248 → phaseCheck j=true :=
  runSound phaseCheck 1216 32 (by decide +kernel)
private theorem leaf1248 : ∀ j, 1248≤j → j<1280 → phaseCheck j=true :=
  runSound phaseCheck 1248 32 (by decide +kernel)
private theorem leaf1280 : ∀ j, 1280≤j → j<1312 → phaseCheck j=true :=
  runSound phaseCheck 1280 32 (by decide +kernel)
private theorem leaf1312 : ∀ j, 1312≤j → j<1344 → phaseCheck j=true :=
  runSound phaseCheck 1312 32 (by decide +kernel)
private theorem leaf1344 : ∀ j, 1344≤j → j<1376 → phaseCheck j=true :=
  runSound phaseCheck 1344 32 (by decide +kernel)
private theorem leaf1376 : ∀ j, 1376≤j → j<1408 → phaseCheck j=true :=
  runSound phaseCheck 1376 32 (by decide +kernel)
private theorem leaf1408 : ∀ j, 1408≤j → j<1440 → phaseCheck j=true :=
  runSound phaseCheck 1408 32 (by decide +kernel)
private theorem leaf1440 : ∀ j, 1440≤j → j<1472 → phaseCheck j=true :=
  runSound phaseCheck 1440 32 (by decide +kernel)
private theorem leaf1472 : ∀ j, 1472≤j → j<1504 → phaseCheck j=true :=
  runSound phaseCheck 1472 32 (by decide +kernel)
private theorem leaf1504 : ∀ j, 1504≤j → j<1536 → phaseCheck j=true :=
  runSound phaseCheck 1504 32 (by decide +kernel)
private theorem leaf1536 : ∀ j, 1536≤j → j<1568 → phaseCheck j=true :=
  runSound phaseCheck 1536 32 (by decide +kernel)
private theorem leaf1568 : ∀ j, 1568≤j → j<1600 → phaseCheck j=true :=
  runSound phaseCheck 1568 32 (by decide +kernel)
private theorem leaf1600 : ∀ j, 1600≤j → j<1632 → phaseCheck j=true :=
  runSound phaseCheck 1600 32 (by decide +kernel)
private theorem leaf1632 : ∀ j, 1632≤j → j<1664 → phaseCheck j=true :=
  runSound phaseCheck 1632 32 (by decide +kernel)
private theorem leaf1664 : ∀ j, 1664≤j → j<1696 → phaseCheck j=true :=
  runSound phaseCheck 1664 32 (by decide +kernel)
private theorem leaf1696 : ∀ j, 1696≤j → j<1728 → phaseCheck j=true :=
  runSound phaseCheck 1696 32 (by decide +kernel)
private theorem leaf1728 : ∀ j, 1728≤j → j<1760 → phaseCheck j=true :=
  runSound phaseCheck 1728 32 (by decide +kernel)
private theorem leaf1760 : ∀ j, 1760≤j → j<1792 → phaseCheck j=true :=
  runSound phaseCheck 1760 32 (by decide +kernel)
private theorem leaf1792 : ∀ j, 1792≤j → j<1824 → phaseCheck j=true :=
  runSound phaseCheck 1792 32 (by decide +kernel)
private theorem leaf1824 : ∀ j, 1824≤j → j<1856 → phaseCheck j=true :=
  runSound phaseCheck 1824 32 (by decide +kernel)
private theorem leaf1856 : ∀ j, 1856≤j → j<1888 → phaseCheck j=true :=
  runSound phaseCheck 1856 32 (by decide +kernel)
private theorem leaf1888 : ∀ j, 1888≤j → j<1920 → phaseCheck j=true :=
  runSound phaseCheck 1888 32 (by decide +kernel)
private theorem leaf1920 : ∀ j, 1920≤j → j<1952 → phaseCheck j=true :=
  runSound phaseCheck 1920 32 (by decide +kernel)
private theorem leaf1952 : ∀ j, 1952≤j → j<1984 → phaseCheck j=true :=
  runSound phaseCheck 1952 32 (by decide +kernel)
private theorem leaf1984 : ∀ j, 1984≤j → j<2016 → phaseCheck j=true :=
  runSound phaseCheck 1984 32 (by decide +kernel)
private theorem leaf2016 : ∀ j, 2016≤j → j<2048 → phaseCheck j=true :=
  runSound phaseCheck 2016 32 (by decide +kernel)
private theorem seg0_64 : ∀ j, 0≤j → j<64 → phaseCheck j=true :=
  joinRuns (i:=0) (a:=32) (b:=32) leaf0 leaf32
private theorem seg64_128 : ∀ j, 64≤j → j<128 → phaseCheck j=true :=
  joinRuns (i:=64) (a:=32) (b:=32) leaf64 leaf96
private theorem seg128_192 : ∀ j, 128≤j → j<192 → phaseCheck j=true :=
  joinRuns (i:=128) (a:=32) (b:=32) leaf128 leaf160
private theorem seg192_256 : ∀ j, 192≤j → j<256 → phaseCheck j=true :=
  joinRuns (i:=192) (a:=32) (b:=32) leaf192 leaf224
private theorem seg256_320 : ∀ j, 256≤j → j<320 → phaseCheck j=true :=
  joinRuns (i:=256) (a:=32) (b:=32) leaf256 leaf288
private theorem seg320_384 : ∀ j, 320≤j → j<384 → phaseCheck j=true :=
  joinRuns (i:=320) (a:=32) (b:=32) leaf320 leaf352
private theorem seg384_448 : ∀ j, 384≤j → j<448 → phaseCheck j=true :=
  joinRuns (i:=384) (a:=32) (b:=32) leaf384 leaf416
private theorem seg448_512 : ∀ j, 448≤j → j<512 → phaseCheck j=true :=
  joinRuns (i:=448) (a:=32) (b:=32) leaf448 leaf480
private theorem seg512_576 : ∀ j, 512≤j → j<576 → phaseCheck j=true :=
  joinRuns (i:=512) (a:=32) (b:=32) leaf512 leaf544
private theorem seg576_640 : ∀ j, 576≤j → j<640 → phaseCheck j=true :=
  joinRuns (i:=576) (a:=32) (b:=32) leaf576 leaf608
private theorem seg640_704 : ∀ j, 640≤j → j<704 → phaseCheck j=true :=
  joinRuns (i:=640) (a:=32) (b:=32) leaf640 leaf672
private theorem seg704_768 : ∀ j, 704≤j → j<768 → phaseCheck j=true :=
  joinRuns (i:=704) (a:=32) (b:=32) leaf704 leaf736
private theorem seg768_832 : ∀ j, 768≤j → j<832 → phaseCheck j=true :=
  joinRuns (i:=768) (a:=32) (b:=32) leaf768 leaf800
private theorem seg832_896 : ∀ j, 832≤j → j<896 → phaseCheck j=true :=
  joinRuns (i:=832) (a:=32) (b:=32) leaf832 leaf864
private theorem seg896_960 : ∀ j, 896≤j → j<960 → phaseCheck j=true :=
  joinRuns (i:=896) (a:=32) (b:=32) leaf896 leaf928
private theorem seg960_1024 : ∀ j, 960≤j → j<1024 → phaseCheck j=true :=
  joinRuns (i:=960) (a:=32) (b:=32) leaf960 leaf992
private theorem seg1024_1088 : ∀ j, 1024≤j → j<1088 → phaseCheck j=true :=
  joinRuns (i:=1024) (a:=32) (b:=32) leaf1024 leaf1056
private theorem seg1088_1152 : ∀ j, 1088≤j → j<1152 → phaseCheck j=true :=
  joinRuns (i:=1088) (a:=32) (b:=32) leaf1088 leaf1120
private theorem seg1152_1216 : ∀ j, 1152≤j → j<1216 → phaseCheck j=true :=
  joinRuns (i:=1152) (a:=32) (b:=32) leaf1152 leaf1184
private theorem seg1216_1280 : ∀ j, 1216≤j → j<1280 → phaseCheck j=true :=
  joinRuns (i:=1216) (a:=32) (b:=32) leaf1216 leaf1248
private theorem seg1280_1344 : ∀ j, 1280≤j → j<1344 → phaseCheck j=true :=
  joinRuns (i:=1280) (a:=32) (b:=32) leaf1280 leaf1312
private theorem seg1344_1408 : ∀ j, 1344≤j → j<1408 → phaseCheck j=true :=
  joinRuns (i:=1344) (a:=32) (b:=32) leaf1344 leaf1376
private theorem seg1408_1472 : ∀ j, 1408≤j → j<1472 → phaseCheck j=true :=
  joinRuns (i:=1408) (a:=32) (b:=32) leaf1408 leaf1440
private theorem seg1472_1536 : ∀ j, 1472≤j → j<1536 → phaseCheck j=true :=
  joinRuns (i:=1472) (a:=32) (b:=32) leaf1472 leaf1504
private theorem seg1536_1600 : ∀ j, 1536≤j → j<1600 → phaseCheck j=true :=
  joinRuns (i:=1536) (a:=32) (b:=32) leaf1536 leaf1568
private theorem seg1600_1664 : ∀ j, 1600≤j → j<1664 → phaseCheck j=true :=
  joinRuns (i:=1600) (a:=32) (b:=32) leaf1600 leaf1632
private theorem seg1664_1728 : ∀ j, 1664≤j → j<1728 → phaseCheck j=true :=
  joinRuns (i:=1664) (a:=32) (b:=32) leaf1664 leaf1696
private theorem seg1728_1792 : ∀ j, 1728≤j → j<1792 → phaseCheck j=true :=
  joinRuns (i:=1728) (a:=32) (b:=32) leaf1728 leaf1760
private theorem seg1792_1856 : ∀ j, 1792≤j → j<1856 → phaseCheck j=true :=
  joinRuns (i:=1792) (a:=32) (b:=32) leaf1792 leaf1824
private theorem seg1856_1920 : ∀ j, 1856≤j → j<1920 → phaseCheck j=true :=
  joinRuns (i:=1856) (a:=32) (b:=32) leaf1856 leaf1888
private theorem seg1920_1984 : ∀ j, 1920≤j → j<1984 → phaseCheck j=true :=
  joinRuns (i:=1920) (a:=32) (b:=32) leaf1920 leaf1952
private theorem seg1984_2048 : ∀ j, 1984≤j → j<2048 → phaseCheck j=true :=
  joinRuns (i:=1984) (a:=32) (b:=32) leaf1984 leaf2016
private theorem seg0_128 : ∀ j, 0≤j → j<128 → phaseCheck j=true :=
  joinRuns (i:=0) (a:=64) (b:=64) seg0_64 seg64_128
private theorem seg128_256 : ∀ j, 128≤j → j<256 → phaseCheck j=true :=
  joinRuns (i:=128) (a:=64) (b:=64) seg128_192 seg192_256
private theorem seg256_384 : ∀ j, 256≤j → j<384 → phaseCheck j=true :=
  joinRuns (i:=256) (a:=64) (b:=64) seg256_320 seg320_384
private theorem seg384_512 : ∀ j, 384≤j → j<512 → phaseCheck j=true :=
  joinRuns (i:=384) (a:=64) (b:=64) seg384_448 seg448_512
private theorem seg512_640 : ∀ j, 512≤j → j<640 → phaseCheck j=true :=
  joinRuns (i:=512) (a:=64) (b:=64) seg512_576 seg576_640
private theorem seg640_768 : ∀ j, 640≤j → j<768 → phaseCheck j=true :=
  joinRuns (i:=640) (a:=64) (b:=64) seg640_704 seg704_768
private theorem seg768_896 : ∀ j, 768≤j → j<896 → phaseCheck j=true :=
  joinRuns (i:=768) (a:=64) (b:=64) seg768_832 seg832_896
private theorem seg896_1024 : ∀ j, 896≤j → j<1024 → phaseCheck j=true :=
  joinRuns (i:=896) (a:=64) (b:=64) seg896_960 seg960_1024
private theorem seg1024_1152 : ∀ j, 1024≤j → j<1152 → phaseCheck j=true :=
  joinRuns (i:=1024) (a:=64) (b:=64) seg1024_1088 seg1088_1152
private theorem seg1152_1280 : ∀ j, 1152≤j → j<1280 → phaseCheck j=true :=
  joinRuns (i:=1152) (a:=64) (b:=64) seg1152_1216 seg1216_1280
private theorem seg1280_1408 : ∀ j, 1280≤j → j<1408 → phaseCheck j=true :=
  joinRuns (i:=1280) (a:=64) (b:=64) seg1280_1344 seg1344_1408
private theorem seg1408_1536 : ∀ j, 1408≤j → j<1536 → phaseCheck j=true :=
  joinRuns (i:=1408) (a:=64) (b:=64) seg1408_1472 seg1472_1536
private theorem seg1536_1664 : ∀ j, 1536≤j → j<1664 → phaseCheck j=true :=
  joinRuns (i:=1536) (a:=64) (b:=64) seg1536_1600 seg1600_1664
private theorem seg1664_1792 : ∀ j, 1664≤j → j<1792 → phaseCheck j=true :=
  joinRuns (i:=1664) (a:=64) (b:=64) seg1664_1728 seg1728_1792
private theorem seg1792_1920 : ∀ j, 1792≤j → j<1920 → phaseCheck j=true :=
  joinRuns (i:=1792) (a:=64) (b:=64) seg1792_1856 seg1856_1920
private theorem seg1920_2048 : ∀ j, 1920≤j → j<2048 → phaseCheck j=true :=
  joinRuns (i:=1920) (a:=64) (b:=64) seg1920_1984 seg1984_2048
private theorem seg0_256 : ∀ j, 0≤j → j<256 → phaseCheck j=true :=
  joinRuns (i:=0) (a:=128) (b:=128) seg0_128 seg128_256
private theorem seg256_512 : ∀ j, 256≤j → j<512 → phaseCheck j=true :=
  joinRuns (i:=256) (a:=128) (b:=128) seg256_384 seg384_512
private theorem seg512_768 : ∀ j, 512≤j → j<768 → phaseCheck j=true :=
  joinRuns (i:=512) (a:=128) (b:=128) seg512_640 seg640_768
private theorem seg768_1024 : ∀ j, 768≤j → j<1024 → phaseCheck j=true :=
  joinRuns (i:=768) (a:=128) (b:=128) seg768_896 seg896_1024
private theorem seg1024_1280 : ∀ j, 1024≤j → j<1280 → phaseCheck j=true :=
  joinRuns (i:=1024) (a:=128) (b:=128) seg1024_1152 seg1152_1280
private theorem seg1280_1536 : ∀ j, 1280≤j → j<1536 → phaseCheck j=true :=
  joinRuns (i:=1280) (a:=128) (b:=128) seg1280_1408 seg1408_1536
private theorem seg1536_1792 : ∀ j, 1536≤j → j<1792 → phaseCheck j=true :=
  joinRuns (i:=1536) (a:=128) (b:=128) seg1536_1664 seg1664_1792
private theorem seg1792_2048 : ∀ j, 1792≤j → j<2048 → phaseCheck j=true :=
  joinRuns (i:=1792) (a:=128) (b:=128) seg1792_1920 seg1920_2048
private theorem seg0_512 : ∀ j, 0≤j → j<512 → phaseCheck j=true :=
  joinRuns (i:=0) (a:=256) (b:=256) seg0_256 seg256_512
private theorem seg512_1024 : ∀ j, 512≤j → j<1024 → phaseCheck j=true :=
  joinRuns (i:=512) (a:=256) (b:=256) seg512_768 seg768_1024
private theorem seg1024_1536 : ∀ j, 1024≤j → j<1536 → phaseCheck j=true :=
  joinRuns (i:=1024) (a:=256) (b:=256) seg1024_1280 seg1280_1536
private theorem seg1536_2048 : ∀ j, 1536≤j → j<2048 → phaseCheck j=true :=
  joinRuns (i:=1536) (a:=256) (b:=256) seg1536_1792 seg1792_2048
private theorem seg0_1024 : ∀ j, 0≤j → j<1024 → phaseCheck j=true :=
  joinRuns (i:=0) (a:=512) (b:=512) seg0_512 seg512_1024
private theorem seg1024_2048 : ∀ j, 1024≤j → j<2048 → phaseCheck j=true :=
  joinRuns (i:=1024) (a:=512) (b:=512) seg1024_1536 seg1536_2048
private theorem seg0_2048 : ∀ j, 0≤j → j<2048 → phaseCheck j=true :=
  joinRuns (i:=0) (a:=1024) (b:=1024) seg0_1024 seg1024_2048
theorem phaseStripe0 : ∀ j, 0≤j → j<2048 → phaseCheck j=true := seg0_2048
end SplineGap.Dual.Witness
