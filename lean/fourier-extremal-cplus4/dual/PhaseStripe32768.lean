import PhaseCoordinates
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SplineGap.Dual.Witness
private theorem leaf32768 : ∀ j, 32768≤j → j<32800 → phaseCheck j=true :=
  runSound phaseCheck 32768 32 (by decide +kernel)
private theorem leaf32800 : ∀ j, 32800≤j → j<32832 → phaseCheck j=true :=
  runSound phaseCheck 32800 32 (by decide +kernel)
private theorem leaf32832 : ∀ j, 32832≤j → j<32864 → phaseCheck j=true :=
  runSound phaseCheck 32832 32 (by decide +kernel)
private theorem leaf32864 : ∀ j, 32864≤j → j<32896 → phaseCheck j=true :=
  runSound phaseCheck 32864 32 (by decide +kernel)
private theorem leaf32896 : ∀ j, 32896≤j → j<32928 → phaseCheck j=true :=
  runSound phaseCheck 32896 32 (by decide +kernel)
private theorem leaf32928 : ∀ j, 32928≤j → j<32960 → phaseCheck j=true :=
  runSound phaseCheck 32928 32 (by decide +kernel)
private theorem leaf32960 : ∀ j, 32960≤j → j<32992 → phaseCheck j=true :=
  runSound phaseCheck 32960 32 (by decide +kernel)
private theorem leaf32992 : ∀ j, 32992≤j → j<33024 → phaseCheck j=true :=
  runSound phaseCheck 32992 32 (by decide +kernel)
private theorem leaf33024 : ∀ j, 33024≤j → j<33056 → phaseCheck j=true :=
  runSound phaseCheck 33024 32 (by decide +kernel)
private theorem leaf33056 : ∀ j, 33056≤j → j<33088 → phaseCheck j=true :=
  runSound phaseCheck 33056 32 (by decide +kernel)
private theorem leaf33088 : ∀ j, 33088≤j → j<33120 → phaseCheck j=true :=
  runSound phaseCheck 33088 32 (by decide +kernel)
private theorem leaf33120 : ∀ j, 33120≤j → j<33152 → phaseCheck j=true :=
  runSound phaseCheck 33120 32 (by decide +kernel)
private theorem leaf33152 : ∀ j, 33152≤j → j<33184 → phaseCheck j=true :=
  runSound phaseCheck 33152 32 (by decide +kernel)
private theorem leaf33184 : ∀ j, 33184≤j → j<33216 → phaseCheck j=true :=
  runSound phaseCheck 33184 32 (by decide +kernel)
private theorem leaf33216 : ∀ j, 33216≤j → j<33248 → phaseCheck j=true :=
  runSound phaseCheck 33216 32 (by decide +kernel)
private theorem leaf33248 : ∀ j, 33248≤j → j<33280 → phaseCheck j=true :=
  runSound phaseCheck 33248 32 (by decide +kernel)
private theorem leaf33280 : ∀ j, 33280≤j → j<33312 → phaseCheck j=true :=
  runSound phaseCheck 33280 32 (by decide +kernel)
private theorem leaf33312 : ∀ j, 33312≤j → j<33344 → phaseCheck j=true :=
  runSound phaseCheck 33312 32 (by decide +kernel)
private theorem leaf33344 : ∀ j, 33344≤j → j<33376 → phaseCheck j=true :=
  runSound phaseCheck 33344 32 (by decide +kernel)
private theorem leaf33376 : ∀ j, 33376≤j → j<33408 → phaseCheck j=true :=
  runSound phaseCheck 33376 32 (by decide +kernel)
private theorem leaf33408 : ∀ j, 33408≤j → j<33440 → phaseCheck j=true :=
  runSound phaseCheck 33408 32 (by decide +kernel)
private theorem leaf33440 : ∀ j, 33440≤j → j<33472 → phaseCheck j=true :=
  runSound phaseCheck 33440 32 (by decide +kernel)
private theorem leaf33472 : ∀ j, 33472≤j → j<33504 → phaseCheck j=true :=
  runSound phaseCheck 33472 32 (by decide +kernel)
private theorem leaf33504 : ∀ j, 33504≤j → j<33536 → phaseCheck j=true :=
  runSound phaseCheck 33504 32 (by decide +kernel)
private theorem leaf33536 : ∀ j, 33536≤j → j<33568 → phaseCheck j=true :=
  runSound phaseCheck 33536 32 (by decide +kernel)
private theorem leaf33568 : ∀ j, 33568≤j → j<33600 → phaseCheck j=true :=
  runSound phaseCheck 33568 32 (by decide +kernel)
private theorem leaf33600 : ∀ j, 33600≤j → j<33632 → phaseCheck j=true :=
  runSound phaseCheck 33600 32 (by decide +kernel)
private theorem leaf33632 : ∀ j, 33632≤j → j<33664 → phaseCheck j=true :=
  runSound phaseCheck 33632 32 (by decide +kernel)
private theorem leaf33664 : ∀ j, 33664≤j → j<33696 → phaseCheck j=true :=
  runSound phaseCheck 33664 32 (by decide +kernel)
private theorem leaf33696 : ∀ j, 33696≤j → j<33728 → phaseCheck j=true :=
  runSound phaseCheck 33696 32 (by decide +kernel)
private theorem leaf33728 : ∀ j, 33728≤j → j<33760 → phaseCheck j=true :=
  runSound phaseCheck 33728 32 (by decide +kernel)
private theorem leaf33760 : ∀ j, 33760≤j → j<33792 → phaseCheck j=true :=
  runSound phaseCheck 33760 32 (by decide +kernel)
private theorem leaf33792 : ∀ j, 33792≤j → j<33824 → phaseCheck j=true :=
  runSound phaseCheck 33792 32 (by decide +kernel)
private theorem leaf33824 : ∀ j, 33824≤j → j<33856 → phaseCheck j=true :=
  runSound phaseCheck 33824 32 (by decide +kernel)
private theorem leaf33856 : ∀ j, 33856≤j → j<33888 → phaseCheck j=true :=
  runSound phaseCheck 33856 32 (by decide +kernel)
private theorem leaf33888 : ∀ j, 33888≤j → j<33920 → phaseCheck j=true :=
  runSound phaseCheck 33888 32 (by decide +kernel)
private theorem leaf33920 : ∀ j, 33920≤j → j<33952 → phaseCheck j=true :=
  runSound phaseCheck 33920 32 (by decide +kernel)
private theorem leaf33952 : ∀ j, 33952≤j → j<33984 → phaseCheck j=true :=
  runSound phaseCheck 33952 32 (by decide +kernel)
private theorem leaf33984 : ∀ j, 33984≤j → j<34016 → phaseCheck j=true :=
  runSound phaseCheck 33984 32 (by decide +kernel)
private theorem leaf34016 : ∀ j, 34016≤j → j<34048 → phaseCheck j=true :=
  runSound phaseCheck 34016 32 (by decide +kernel)
private theorem leaf34048 : ∀ j, 34048≤j → j<34080 → phaseCheck j=true :=
  runSound phaseCheck 34048 32 (by decide +kernel)
private theorem leaf34080 : ∀ j, 34080≤j → j<34112 → phaseCheck j=true :=
  runSound phaseCheck 34080 32 (by decide +kernel)
private theorem leaf34112 : ∀ j, 34112≤j → j<34144 → phaseCheck j=true :=
  runSound phaseCheck 34112 32 (by decide +kernel)
private theorem leaf34144 : ∀ j, 34144≤j → j<34176 → phaseCheck j=true :=
  runSound phaseCheck 34144 32 (by decide +kernel)
private theorem leaf34176 : ∀ j, 34176≤j → j<34208 → phaseCheck j=true :=
  runSound phaseCheck 34176 32 (by decide +kernel)
private theorem leaf34208 : ∀ j, 34208≤j → j<34240 → phaseCheck j=true :=
  runSound phaseCheck 34208 32 (by decide +kernel)
private theorem leaf34240 : ∀ j, 34240≤j → j<34272 → phaseCheck j=true :=
  runSound phaseCheck 34240 32 (by decide +kernel)
private theorem leaf34272 : ∀ j, 34272≤j → j<34304 → phaseCheck j=true :=
  runSound phaseCheck 34272 32 (by decide +kernel)
private theorem leaf34304 : ∀ j, 34304≤j → j<34336 → phaseCheck j=true :=
  runSound phaseCheck 34304 32 (by decide +kernel)
private theorem leaf34336 : ∀ j, 34336≤j → j<34368 → phaseCheck j=true :=
  runSound phaseCheck 34336 32 (by decide +kernel)
private theorem leaf34368 : ∀ j, 34368≤j → j<34400 → phaseCheck j=true :=
  runSound phaseCheck 34368 32 (by decide +kernel)
private theorem leaf34400 : ∀ j, 34400≤j → j<34432 → phaseCheck j=true :=
  runSound phaseCheck 34400 32 (by decide +kernel)
private theorem leaf34432 : ∀ j, 34432≤j → j<34464 → phaseCheck j=true :=
  runSound phaseCheck 34432 32 (by decide +kernel)
private theorem leaf34464 : ∀ j, 34464≤j → j<34496 → phaseCheck j=true :=
  runSound phaseCheck 34464 32 (by decide +kernel)
private theorem leaf34496 : ∀ j, 34496≤j → j<34528 → phaseCheck j=true :=
  runSound phaseCheck 34496 32 (by decide +kernel)
private theorem leaf34528 : ∀ j, 34528≤j → j<34560 → phaseCheck j=true :=
  runSound phaseCheck 34528 32 (by decide +kernel)
private theorem leaf34560 : ∀ j, 34560≤j → j<34592 → phaseCheck j=true :=
  runSound phaseCheck 34560 32 (by decide +kernel)
private theorem leaf34592 : ∀ j, 34592≤j → j<34624 → phaseCheck j=true :=
  runSound phaseCheck 34592 32 (by decide +kernel)
private theorem leaf34624 : ∀ j, 34624≤j → j<34656 → phaseCheck j=true :=
  runSound phaseCheck 34624 32 (by decide +kernel)
private theorem leaf34656 : ∀ j, 34656≤j → j<34688 → phaseCheck j=true :=
  runSound phaseCheck 34656 32 (by decide +kernel)
private theorem leaf34688 : ∀ j, 34688≤j → j<34720 → phaseCheck j=true :=
  runSound phaseCheck 34688 32 (by decide +kernel)
private theorem leaf34720 : ∀ j, 34720≤j → j<34752 → phaseCheck j=true :=
  runSound phaseCheck 34720 32 (by decide +kernel)
private theorem leaf34752 : ∀ j, 34752≤j → j<34784 → phaseCheck j=true :=
  runSound phaseCheck 34752 32 (by decide +kernel)
private theorem leaf34784 : ∀ j, 34784≤j → j<34816 → phaseCheck j=true :=
  runSound phaseCheck 34784 32 (by decide +kernel)
private theorem seg32768_32832 : ∀ j, 32768≤j → j<32832 → phaseCheck j=true :=
  joinRuns (i:=32768) (a:=32) (b:=32) leaf32768 leaf32800
private theorem seg32832_32896 : ∀ j, 32832≤j → j<32896 → phaseCheck j=true :=
  joinRuns (i:=32832) (a:=32) (b:=32) leaf32832 leaf32864
private theorem seg32896_32960 : ∀ j, 32896≤j → j<32960 → phaseCheck j=true :=
  joinRuns (i:=32896) (a:=32) (b:=32) leaf32896 leaf32928
private theorem seg32960_33024 : ∀ j, 32960≤j → j<33024 → phaseCheck j=true :=
  joinRuns (i:=32960) (a:=32) (b:=32) leaf32960 leaf32992
private theorem seg33024_33088 : ∀ j, 33024≤j → j<33088 → phaseCheck j=true :=
  joinRuns (i:=33024) (a:=32) (b:=32) leaf33024 leaf33056
private theorem seg33088_33152 : ∀ j, 33088≤j → j<33152 → phaseCheck j=true :=
  joinRuns (i:=33088) (a:=32) (b:=32) leaf33088 leaf33120
private theorem seg33152_33216 : ∀ j, 33152≤j → j<33216 → phaseCheck j=true :=
  joinRuns (i:=33152) (a:=32) (b:=32) leaf33152 leaf33184
private theorem seg33216_33280 : ∀ j, 33216≤j → j<33280 → phaseCheck j=true :=
  joinRuns (i:=33216) (a:=32) (b:=32) leaf33216 leaf33248
private theorem seg33280_33344 : ∀ j, 33280≤j → j<33344 → phaseCheck j=true :=
  joinRuns (i:=33280) (a:=32) (b:=32) leaf33280 leaf33312
private theorem seg33344_33408 : ∀ j, 33344≤j → j<33408 → phaseCheck j=true :=
  joinRuns (i:=33344) (a:=32) (b:=32) leaf33344 leaf33376
private theorem seg33408_33472 : ∀ j, 33408≤j → j<33472 → phaseCheck j=true :=
  joinRuns (i:=33408) (a:=32) (b:=32) leaf33408 leaf33440
private theorem seg33472_33536 : ∀ j, 33472≤j → j<33536 → phaseCheck j=true :=
  joinRuns (i:=33472) (a:=32) (b:=32) leaf33472 leaf33504
private theorem seg33536_33600 : ∀ j, 33536≤j → j<33600 → phaseCheck j=true :=
  joinRuns (i:=33536) (a:=32) (b:=32) leaf33536 leaf33568
private theorem seg33600_33664 : ∀ j, 33600≤j → j<33664 → phaseCheck j=true :=
  joinRuns (i:=33600) (a:=32) (b:=32) leaf33600 leaf33632
private theorem seg33664_33728 : ∀ j, 33664≤j → j<33728 → phaseCheck j=true :=
  joinRuns (i:=33664) (a:=32) (b:=32) leaf33664 leaf33696
private theorem seg33728_33792 : ∀ j, 33728≤j → j<33792 → phaseCheck j=true :=
  joinRuns (i:=33728) (a:=32) (b:=32) leaf33728 leaf33760
private theorem seg33792_33856 : ∀ j, 33792≤j → j<33856 → phaseCheck j=true :=
  joinRuns (i:=33792) (a:=32) (b:=32) leaf33792 leaf33824
private theorem seg33856_33920 : ∀ j, 33856≤j → j<33920 → phaseCheck j=true :=
  joinRuns (i:=33856) (a:=32) (b:=32) leaf33856 leaf33888
private theorem seg33920_33984 : ∀ j, 33920≤j → j<33984 → phaseCheck j=true :=
  joinRuns (i:=33920) (a:=32) (b:=32) leaf33920 leaf33952
private theorem seg33984_34048 : ∀ j, 33984≤j → j<34048 → phaseCheck j=true :=
  joinRuns (i:=33984) (a:=32) (b:=32) leaf33984 leaf34016
private theorem seg34048_34112 : ∀ j, 34048≤j → j<34112 → phaseCheck j=true :=
  joinRuns (i:=34048) (a:=32) (b:=32) leaf34048 leaf34080
private theorem seg34112_34176 : ∀ j, 34112≤j → j<34176 → phaseCheck j=true :=
  joinRuns (i:=34112) (a:=32) (b:=32) leaf34112 leaf34144
private theorem seg34176_34240 : ∀ j, 34176≤j → j<34240 → phaseCheck j=true :=
  joinRuns (i:=34176) (a:=32) (b:=32) leaf34176 leaf34208
private theorem seg34240_34304 : ∀ j, 34240≤j → j<34304 → phaseCheck j=true :=
  joinRuns (i:=34240) (a:=32) (b:=32) leaf34240 leaf34272
private theorem seg34304_34368 : ∀ j, 34304≤j → j<34368 → phaseCheck j=true :=
  joinRuns (i:=34304) (a:=32) (b:=32) leaf34304 leaf34336
private theorem seg34368_34432 : ∀ j, 34368≤j → j<34432 → phaseCheck j=true :=
  joinRuns (i:=34368) (a:=32) (b:=32) leaf34368 leaf34400
private theorem seg34432_34496 : ∀ j, 34432≤j → j<34496 → phaseCheck j=true :=
  joinRuns (i:=34432) (a:=32) (b:=32) leaf34432 leaf34464
private theorem seg34496_34560 : ∀ j, 34496≤j → j<34560 → phaseCheck j=true :=
  joinRuns (i:=34496) (a:=32) (b:=32) leaf34496 leaf34528
private theorem seg34560_34624 : ∀ j, 34560≤j → j<34624 → phaseCheck j=true :=
  joinRuns (i:=34560) (a:=32) (b:=32) leaf34560 leaf34592
private theorem seg34624_34688 : ∀ j, 34624≤j → j<34688 → phaseCheck j=true :=
  joinRuns (i:=34624) (a:=32) (b:=32) leaf34624 leaf34656
private theorem seg34688_34752 : ∀ j, 34688≤j → j<34752 → phaseCheck j=true :=
  joinRuns (i:=34688) (a:=32) (b:=32) leaf34688 leaf34720
private theorem seg34752_34816 : ∀ j, 34752≤j → j<34816 → phaseCheck j=true :=
  joinRuns (i:=34752) (a:=32) (b:=32) leaf34752 leaf34784
private theorem seg32768_32896 : ∀ j, 32768≤j → j<32896 → phaseCheck j=true :=
  joinRuns (i:=32768) (a:=64) (b:=64) seg32768_32832 seg32832_32896
private theorem seg32896_33024 : ∀ j, 32896≤j → j<33024 → phaseCheck j=true :=
  joinRuns (i:=32896) (a:=64) (b:=64) seg32896_32960 seg32960_33024
private theorem seg33024_33152 : ∀ j, 33024≤j → j<33152 → phaseCheck j=true :=
  joinRuns (i:=33024) (a:=64) (b:=64) seg33024_33088 seg33088_33152
private theorem seg33152_33280 : ∀ j, 33152≤j → j<33280 → phaseCheck j=true :=
  joinRuns (i:=33152) (a:=64) (b:=64) seg33152_33216 seg33216_33280
private theorem seg33280_33408 : ∀ j, 33280≤j → j<33408 → phaseCheck j=true :=
  joinRuns (i:=33280) (a:=64) (b:=64) seg33280_33344 seg33344_33408
private theorem seg33408_33536 : ∀ j, 33408≤j → j<33536 → phaseCheck j=true :=
  joinRuns (i:=33408) (a:=64) (b:=64) seg33408_33472 seg33472_33536
private theorem seg33536_33664 : ∀ j, 33536≤j → j<33664 → phaseCheck j=true :=
  joinRuns (i:=33536) (a:=64) (b:=64) seg33536_33600 seg33600_33664
private theorem seg33664_33792 : ∀ j, 33664≤j → j<33792 → phaseCheck j=true :=
  joinRuns (i:=33664) (a:=64) (b:=64) seg33664_33728 seg33728_33792
private theorem seg33792_33920 : ∀ j, 33792≤j → j<33920 → phaseCheck j=true :=
  joinRuns (i:=33792) (a:=64) (b:=64) seg33792_33856 seg33856_33920
private theorem seg33920_34048 : ∀ j, 33920≤j → j<34048 → phaseCheck j=true :=
  joinRuns (i:=33920) (a:=64) (b:=64) seg33920_33984 seg33984_34048
private theorem seg34048_34176 : ∀ j, 34048≤j → j<34176 → phaseCheck j=true :=
  joinRuns (i:=34048) (a:=64) (b:=64) seg34048_34112 seg34112_34176
private theorem seg34176_34304 : ∀ j, 34176≤j → j<34304 → phaseCheck j=true :=
  joinRuns (i:=34176) (a:=64) (b:=64) seg34176_34240 seg34240_34304
private theorem seg34304_34432 : ∀ j, 34304≤j → j<34432 → phaseCheck j=true :=
  joinRuns (i:=34304) (a:=64) (b:=64) seg34304_34368 seg34368_34432
private theorem seg34432_34560 : ∀ j, 34432≤j → j<34560 → phaseCheck j=true :=
  joinRuns (i:=34432) (a:=64) (b:=64) seg34432_34496 seg34496_34560
private theorem seg34560_34688 : ∀ j, 34560≤j → j<34688 → phaseCheck j=true :=
  joinRuns (i:=34560) (a:=64) (b:=64) seg34560_34624 seg34624_34688
private theorem seg34688_34816 : ∀ j, 34688≤j → j<34816 → phaseCheck j=true :=
  joinRuns (i:=34688) (a:=64) (b:=64) seg34688_34752 seg34752_34816
private theorem seg32768_33024 : ∀ j, 32768≤j → j<33024 → phaseCheck j=true :=
  joinRuns (i:=32768) (a:=128) (b:=128) seg32768_32896 seg32896_33024
private theorem seg33024_33280 : ∀ j, 33024≤j → j<33280 → phaseCheck j=true :=
  joinRuns (i:=33024) (a:=128) (b:=128) seg33024_33152 seg33152_33280
private theorem seg33280_33536 : ∀ j, 33280≤j → j<33536 → phaseCheck j=true :=
  joinRuns (i:=33280) (a:=128) (b:=128) seg33280_33408 seg33408_33536
private theorem seg33536_33792 : ∀ j, 33536≤j → j<33792 → phaseCheck j=true :=
  joinRuns (i:=33536) (a:=128) (b:=128) seg33536_33664 seg33664_33792
private theorem seg33792_34048 : ∀ j, 33792≤j → j<34048 → phaseCheck j=true :=
  joinRuns (i:=33792) (a:=128) (b:=128) seg33792_33920 seg33920_34048
private theorem seg34048_34304 : ∀ j, 34048≤j → j<34304 → phaseCheck j=true :=
  joinRuns (i:=34048) (a:=128) (b:=128) seg34048_34176 seg34176_34304
private theorem seg34304_34560 : ∀ j, 34304≤j → j<34560 → phaseCheck j=true :=
  joinRuns (i:=34304) (a:=128) (b:=128) seg34304_34432 seg34432_34560
private theorem seg34560_34816 : ∀ j, 34560≤j → j<34816 → phaseCheck j=true :=
  joinRuns (i:=34560) (a:=128) (b:=128) seg34560_34688 seg34688_34816
private theorem seg32768_33280 : ∀ j, 32768≤j → j<33280 → phaseCheck j=true :=
  joinRuns (i:=32768) (a:=256) (b:=256) seg32768_33024 seg33024_33280
private theorem seg33280_33792 : ∀ j, 33280≤j → j<33792 → phaseCheck j=true :=
  joinRuns (i:=33280) (a:=256) (b:=256) seg33280_33536 seg33536_33792
private theorem seg33792_34304 : ∀ j, 33792≤j → j<34304 → phaseCheck j=true :=
  joinRuns (i:=33792) (a:=256) (b:=256) seg33792_34048 seg34048_34304
private theorem seg34304_34816 : ∀ j, 34304≤j → j<34816 → phaseCheck j=true :=
  joinRuns (i:=34304) (a:=256) (b:=256) seg34304_34560 seg34560_34816
private theorem seg32768_33792 : ∀ j, 32768≤j → j<33792 → phaseCheck j=true :=
  joinRuns (i:=32768) (a:=512) (b:=512) seg32768_33280 seg33280_33792
private theorem seg33792_34816 : ∀ j, 33792≤j → j<34816 → phaseCheck j=true :=
  joinRuns (i:=33792) (a:=512) (b:=512) seg33792_34304 seg34304_34816
private theorem seg32768_34816 : ∀ j, 32768≤j → j<34816 → phaseCheck j=true :=
  joinRuns (i:=32768) (a:=1024) (b:=1024) seg32768_33792 seg33792_34816
theorem phaseStripe32768 : ∀ j, 32768≤j → j<34816 → phaseCheck j=true := seg32768_34816
end SplineGap.Dual.Witness
