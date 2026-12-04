import PhaseCoordinates
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SplineGap.Dual.Witness
private theorem leaf4096 : ∀ j, 4096≤j → j<4128 → phaseCheck j=true :=
  runSound phaseCheck 4096 32 (by decide +kernel)
private theorem leaf4128 : ∀ j, 4128≤j → j<4160 → phaseCheck j=true :=
  runSound phaseCheck 4128 32 (by decide +kernel)
private theorem leaf4160 : ∀ j, 4160≤j → j<4192 → phaseCheck j=true :=
  runSound phaseCheck 4160 32 (by decide +kernel)
private theorem leaf4192 : ∀ j, 4192≤j → j<4224 → phaseCheck j=true :=
  runSound phaseCheck 4192 32 (by decide +kernel)
private theorem leaf4224 : ∀ j, 4224≤j → j<4256 → phaseCheck j=true :=
  runSound phaseCheck 4224 32 (by decide +kernel)
private theorem leaf4256 : ∀ j, 4256≤j → j<4288 → phaseCheck j=true :=
  runSound phaseCheck 4256 32 (by decide +kernel)
private theorem leaf4288 : ∀ j, 4288≤j → j<4320 → phaseCheck j=true :=
  runSound phaseCheck 4288 32 (by decide +kernel)
private theorem leaf4320 : ∀ j, 4320≤j → j<4352 → phaseCheck j=true :=
  runSound phaseCheck 4320 32 (by decide +kernel)
private theorem leaf4352 : ∀ j, 4352≤j → j<4384 → phaseCheck j=true :=
  runSound phaseCheck 4352 32 (by decide +kernel)
private theorem leaf4384 : ∀ j, 4384≤j → j<4416 → phaseCheck j=true :=
  runSound phaseCheck 4384 32 (by decide +kernel)
private theorem leaf4416 : ∀ j, 4416≤j → j<4448 → phaseCheck j=true :=
  runSound phaseCheck 4416 32 (by decide +kernel)
private theorem leaf4448 : ∀ j, 4448≤j → j<4480 → phaseCheck j=true :=
  runSound phaseCheck 4448 32 (by decide +kernel)
private theorem leaf4480 : ∀ j, 4480≤j → j<4512 → phaseCheck j=true :=
  runSound phaseCheck 4480 32 (by decide +kernel)
private theorem leaf4512 : ∀ j, 4512≤j → j<4544 → phaseCheck j=true :=
  runSound phaseCheck 4512 32 (by decide +kernel)
private theorem leaf4544 : ∀ j, 4544≤j → j<4576 → phaseCheck j=true :=
  runSound phaseCheck 4544 32 (by decide +kernel)
private theorem leaf4576 : ∀ j, 4576≤j → j<4608 → phaseCheck j=true :=
  runSound phaseCheck 4576 32 (by decide +kernel)
private theorem leaf4608 : ∀ j, 4608≤j → j<4640 → phaseCheck j=true :=
  runSound phaseCheck 4608 32 (by decide +kernel)
private theorem leaf4640 : ∀ j, 4640≤j → j<4672 → phaseCheck j=true :=
  runSound phaseCheck 4640 32 (by decide +kernel)
private theorem leaf4672 : ∀ j, 4672≤j → j<4704 → phaseCheck j=true :=
  runSound phaseCheck 4672 32 (by decide +kernel)
private theorem leaf4704 : ∀ j, 4704≤j → j<4736 → phaseCheck j=true :=
  runSound phaseCheck 4704 32 (by decide +kernel)
private theorem leaf4736 : ∀ j, 4736≤j → j<4768 → phaseCheck j=true :=
  runSound phaseCheck 4736 32 (by decide +kernel)
private theorem leaf4768 : ∀ j, 4768≤j → j<4800 → phaseCheck j=true :=
  runSound phaseCheck 4768 32 (by decide +kernel)
private theorem leaf4800 : ∀ j, 4800≤j → j<4832 → phaseCheck j=true :=
  runSound phaseCheck 4800 32 (by decide +kernel)
private theorem leaf4832 : ∀ j, 4832≤j → j<4864 → phaseCheck j=true :=
  runSound phaseCheck 4832 32 (by decide +kernel)
private theorem leaf4864 : ∀ j, 4864≤j → j<4896 → phaseCheck j=true :=
  runSound phaseCheck 4864 32 (by decide +kernel)
private theorem leaf4896 : ∀ j, 4896≤j → j<4928 → phaseCheck j=true :=
  runSound phaseCheck 4896 32 (by decide +kernel)
private theorem leaf4928 : ∀ j, 4928≤j → j<4960 → phaseCheck j=true :=
  runSound phaseCheck 4928 32 (by decide +kernel)
private theorem leaf4960 : ∀ j, 4960≤j → j<4992 → phaseCheck j=true :=
  runSound phaseCheck 4960 32 (by decide +kernel)
private theorem leaf4992 : ∀ j, 4992≤j → j<5024 → phaseCheck j=true :=
  runSound phaseCheck 4992 32 (by decide +kernel)
private theorem leaf5024 : ∀ j, 5024≤j → j<5056 → phaseCheck j=true :=
  runSound phaseCheck 5024 32 (by decide +kernel)
private theorem leaf5056 : ∀ j, 5056≤j → j<5088 → phaseCheck j=true :=
  runSound phaseCheck 5056 32 (by decide +kernel)
private theorem leaf5088 : ∀ j, 5088≤j → j<5120 → phaseCheck j=true :=
  runSound phaseCheck 5088 32 (by decide +kernel)
private theorem leaf5120 : ∀ j, 5120≤j → j<5152 → phaseCheck j=true :=
  runSound phaseCheck 5120 32 (by decide +kernel)
private theorem leaf5152 : ∀ j, 5152≤j → j<5184 → phaseCheck j=true :=
  runSound phaseCheck 5152 32 (by decide +kernel)
private theorem leaf5184 : ∀ j, 5184≤j → j<5216 → phaseCheck j=true :=
  runSound phaseCheck 5184 32 (by decide +kernel)
private theorem leaf5216 : ∀ j, 5216≤j → j<5248 → phaseCheck j=true :=
  runSound phaseCheck 5216 32 (by decide +kernel)
private theorem leaf5248 : ∀ j, 5248≤j → j<5280 → phaseCheck j=true :=
  runSound phaseCheck 5248 32 (by decide +kernel)
private theorem leaf5280 : ∀ j, 5280≤j → j<5312 → phaseCheck j=true :=
  runSound phaseCheck 5280 32 (by decide +kernel)
private theorem leaf5312 : ∀ j, 5312≤j → j<5344 → phaseCheck j=true :=
  runSound phaseCheck 5312 32 (by decide +kernel)
private theorem leaf5344 : ∀ j, 5344≤j → j<5376 → phaseCheck j=true :=
  runSound phaseCheck 5344 32 (by decide +kernel)
private theorem leaf5376 : ∀ j, 5376≤j → j<5408 → phaseCheck j=true :=
  runSound phaseCheck 5376 32 (by decide +kernel)
private theorem leaf5408 : ∀ j, 5408≤j → j<5440 → phaseCheck j=true :=
  runSound phaseCheck 5408 32 (by decide +kernel)
private theorem leaf5440 : ∀ j, 5440≤j → j<5472 → phaseCheck j=true :=
  runSound phaseCheck 5440 32 (by decide +kernel)
private theorem leaf5472 : ∀ j, 5472≤j → j<5504 → phaseCheck j=true :=
  runSound phaseCheck 5472 32 (by decide +kernel)
private theorem leaf5504 : ∀ j, 5504≤j → j<5536 → phaseCheck j=true :=
  runSound phaseCheck 5504 32 (by decide +kernel)
private theorem leaf5536 : ∀ j, 5536≤j → j<5568 → phaseCheck j=true :=
  runSound phaseCheck 5536 32 (by decide +kernel)
private theorem leaf5568 : ∀ j, 5568≤j → j<5600 → phaseCheck j=true :=
  runSound phaseCheck 5568 32 (by decide +kernel)
private theorem leaf5600 : ∀ j, 5600≤j → j<5632 → phaseCheck j=true :=
  runSound phaseCheck 5600 32 (by decide +kernel)
private theorem leaf5632 : ∀ j, 5632≤j → j<5664 → phaseCheck j=true :=
  runSound phaseCheck 5632 32 (by decide +kernel)
private theorem leaf5664 : ∀ j, 5664≤j → j<5696 → phaseCheck j=true :=
  runSound phaseCheck 5664 32 (by decide +kernel)
private theorem leaf5696 : ∀ j, 5696≤j → j<5728 → phaseCheck j=true :=
  runSound phaseCheck 5696 32 (by decide +kernel)
private theorem leaf5728 : ∀ j, 5728≤j → j<5760 → phaseCheck j=true :=
  runSound phaseCheck 5728 32 (by decide +kernel)
private theorem leaf5760 : ∀ j, 5760≤j → j<5792 → phaseCheck j=true :=
  runSound phaseCheck 5760 32 (by decide +kernel)
private theorem leaf5792 : ∀ j, 5792≤j → j<5824 → phaseCheck j=true :=
  runSound phaseCheck 5792 32 (by decide +kernel)
private theorem leaf5824 : ∀ j, 5824≤j → j<5856 → phaseCheck j=true :=
  runSound phaseCheck 5824 32 (by decide +kernel)
private theorem leaf5856 : ∀ j, 5856≤j → j<5888 → phaseCheck j=true :=
  runSound phaseCheck 5856 32 (by decide +kernel)
private theorem leaf5888 : ∀ j, 5888≤j → j<5920 → phaseCheck j=true :=
  runSound phaseCheck 5888 32 (by decide +kernel)
private theorem leaf5920 : ∀ j, 5920≤j → j<5952 → phaseCheck j=true :=
  runSound phaseCheck 5920 32 (by decide +kernel)
private theorem leaf5952 : ∀ j, 5952≤j → j<5984 → phaseCheck j=true :=
  runSound phaseCheck 5952 32 (by decide +kernel)
private theorem leaf5984 : ∀ j, 5984≤j → j<6016 → phaseCheck j=true :=
  runSound phaseCheck 5984 32 (by decide +kernel)
private theorem leaf6016 : ∀ j, 6016≤j → j<6048 → phaseCheck j=true :=
  runSound phaseCheck 6016 32 (by decide +kernel)
private theorem leaf6048 : ∀ j, 6048≤j → j<6080 → phaseCheck j=true :=
  runSound phaseCheck 6048 32 (by decide +kernel)
private theorem leaf6080 : ∀ j, 6080≤j → j<6112 → phaseCheck j=true :=
  runSound phaseCheck 6080 32 (by decide +kernel)
private theorem leaf6112 : ∀ j, 6112≤j → j<6144 → phaseCheck j=true :=
  runSound phaseCheck 6112 32 (by decide +kernel)
private theorem seg4096_4160 : ∀ j, 4096≤j → j<4160 → phaseCheck j=true :=
  joinRuns (i:=4096) (a:=32) (b:=32) leaf4096 leaf4128
private theorem seg4160_4224 : ∀ j, 4160≤j → j<4224 → phaseCheck j=true :=
  joinRuns (i:=4160) (a:=32) (b:=32) leaf4160 leaf4192
private theorem seg4224_4288 : ∀ j, 4224≤j → j<4288 → phaseCheck j=true :=
  joinRuns (i:=4224) (a:=32) (b:=32) leaf4224 leaf4256
private theorem seg4288_4352 : ∀ j, 4288≤j → j<4352 → phaseCheck j=true :=
  joinRuns (i:=4288) (a:=32) (b:=32) leaf4288 leaf4320
private theorem seg4352_4416 : ∀ j, 4352≤j → j<4416 → phaseCheck j=true :=
  joinRuns (i:=4352) (a:=32) (b:=32) leaf4352 leaf4384
private theorem seg4416_4480 : ∀ j, 4416≤j → j<4480 → phaseCheck j=true :=
  joinRuns (i:=4416) (a:=32) (b:=32) leaf4416 leaf4448
private theorem seg4480_4544 : ∀ j, 4480≤j → j<4544 → phaseCheck j=true :=
  joinRuns (i:=4480) (a:=32) (b:=32) leaf4480 leaf4512
private theorem seg4544_4608 : ∀ j, 4544≤j → j<4608 → phaseCheck j=true :=
  joinRuns (i:=4544) (a:=32) (b:=32) leaf4544 leaf4576
private theorem seg4608_4672 : ∀ j, 4608≤j → j<4672 → phaseCheck j=true :=
  joinRuns (i:=4608) (a:=32) (b:=32) leaf4608 leaf4640
private theorem seg4672_4736 : ∀ j, 4672≤j → j<4736 → phaseCheck j=true :=
  joinRuns (i:=4672) (a:=32) (b:=32) leaf4672 leaf4704
private theorem seg4736_4800 : ∀ j, 4736≤j → j<4800 → phaseCheck j=true :=
  joinRuns (i:=4736) (a:=32) (b:=32) leaf4736 leaf4768
private theorem seg4800_4864 : ∀ j, 4800≤j → j<4864 → phaseCheck j=true :=
  joinRuns (i:=4800) (a:=32) (b:=32) leaf4800 leaf4832
private theorem seg4864_4928 : ∀ j, 4864≤j → j<4928 → phaseCheck j=true :=
  joinRuns (i:=4864) (a:=32) (b:=32) leaf4864 leaf4896
private theorem seg4928_4992 : ∀ j, 4928≤j → j<4992 → phaseCheck j=true :=
  joinRuns (i:=4928) (a:=32) (b:=32) leaf4928 leaf4960
private theorem seg4992_5056 : ∀ j, 4992≤j → j<5056 → phaseCheck j=true :=
  joinRuns (i:=4992) (a:=32) (b:=32) leaf4992 leaf5024
private theorem seg5056_5120 : ∀ j, 5056≤j → j<5120 → phaseCheck j=true :=
  joinRuns (i:=5056) (a:=32) (b:=32) leaf5056 leaf5088
private theorem seg5120_5184 : ∀ j, 5120≤j → j<5184 → phaseCheck j=true :=
  joinRuns (i:=5120) (a:=32) (b:=32) leaf5120 leaf5152
private theorem seg5184_5248 : ∀ j, 5184≤j → j<5248 → phaseCheck j=true :=
  joinRuns (i:=5184) (a:=32) (b:=32) leaf5184 leaf5216
private theorem seg5248_5312 : ∀ j, 5248≤j → j<5312 → phaseCheck j=true :=
  joinRuns (i:=5248) (a:=32) (b:=32) leaf5248 leaf5280
private theorem seg5312_5376 : ∀ j, 5312≤j → j<5376 → phaseCheck j=true :=
  joinRuns (i:=5312) (a:=32) (b:=32) leaf5312 leaf5344
private theorem seg5376_5440 : ∀ j, 5376≤j → j<5440 → phaseCheck j=true :=
  joinRuns (i:=5376) (a:=32) (b:=32) leaf5376 leaf5408
private theorem seg5440_5504 : ∀ j, 5440≤j → j<5504 → phaseCheck j=true :=
  joinRuns (i:=5440) (a:=32) (b:=32) leaf5440 leaf5472
private theorem seg5504_5568 : ∀ j, 5504≤j → j<5568 → phaseCheck j=true :=
  joinRuns (i:=5504) (a:=32) (b:=32) leaf5504 leaf5536
private theorem seg5568_5632 : ∀ j, 5568≤j → j<5632 → phaseCheck j=true :=
  joinRuns (i:=5568) (a:=32) (b:=32) leaf5568 leaf5600
private theorem seg5632_5696 : ∀ j, 5632≤j → j<5696 → phaseCheck j=true :=
  joinRuns (i:=5632) (a:=32) (b:=32) leaf5632 leaf5664
private theorem seg5696_5760 : ∀ j, 5696≤j → j<5760 → phaseCheck j=true :=
  joinRuns (i:=5696) (a:=32) (b:=32) leaf5696 leaf5728
private theorem seg5760_5824 : ∀ j, 5760≤j → j<5824 → phaseCheck j=true :=
  joinRuns (i:=5760) (a:=32) (b:=32) leaf5760 leaf5792
private theorem seg5824_5888 : ∀ j, 5824≤j → j<5888 → phaseCheck j=true :=
  joinRuns (i:=5824) (a:=32) (b:=32) leaf5824 leaf5856
private theorem seg5888_5952 : ∀ j, 5888≤j → j<5952 → phaseCheck j=true :=
  joinRuns (i:=5888) (a:=32) (b:=32) leaf5888 leaf5920
private theorem seg5952_6016 : ∀ j, 5952≤j → j<6016 → phaseCheck j=true :=
  joinRuns (i:=5952) (a:=32) (b:=32) leaf5952 leaf5984
private theorem seg6016_6080 : ∀ j, 6016≤j → j<6080 → phaseCheck j=true :=
  joinRuns (i:=6016) (a:=32) (b:=32) leaf6016 leaf6048
private theorem seg6080_6144 : ∀ j, 6080≤j → j<6144 → phaseCheck j=true :=
  joinRuns (i:=6080) (a:=32) (b:=32) leaf6080 leaf6112
private theorem seg4096_4224 : ∀ j, 4096≤j → j<4224 → phaseCheck j=true :=
  joinRuns (i:=4096) (a:=64) (b:=64) seg4096_4160 seg4160_4224
private theorem seg4224_4352 : ∀ j, 4224≤j → j<4352 → phaseCheck j=true :=
  joinRuns (i:=4224) (a:=64) (b:=64) seg4224_4288 seg4288_4352
private theorem seg4352_4480 : ∀ j, 4352≤j → j<4480 → phaseCheck j=true :=
  joinRuns (i:=4352) (a:=64) (b:=64) seg4352_4416 seg4416_4480
private theorem seg4480_4608 : ∀ j, 4480≤j → j<4608 → phaseCheck j=true :=
  joinRuns (i:=4480) (a:=64) (b:=64) seg4480_4544 seg4544_4608
private theorem seg4608_4736 : ∀ j, 4608≤j → j<4736 → phaseCheck j=true :=
  joinRuns (i:=4608) (a:=64) (b:=64) seg4608_4672 seg4672_4736
private theorem seg4736_4864 : ∀ j, 4736≤j → j<4864 → phaseCheck j=true :=
  joinRuns (i:=4736) (a:=64) (b:=64) seg4736_4800 seg4800_4864
private theorem seg4864_4992 : ∀ j, 4864≤j → j<4992 → phaseCheck j=true :=
  joinRuns (i:=4864) (a:=64) (b:=64) seg4864_4928 seg4928_4992
private theorem seg4992_5120 : ∀ j, 4992≤j → j<5120 → phaseCheck j=true :=
  joinRuns (i:=4992) (a:=64) (b:=64) seg4992_5056 seg5056_5120
private theorem seg5120_5248 : ∀ j, 5120≤j → j<5248 → phaseCheck j=true :=
  joinRuns (i:=5120) (a:=64) (b:=64) seg5120_5184 seg5184_5248
private theorem seg5248_5376 : ∀ j, 5248≤j → j<5376 → phaseCheck j=true :=
  joinRuns (i:=5248) (a:=64) (b:=64) seg5248_5312 seg5312_5376
private theorem seg5376_5504 : ∀ j, 5376≤j → j<5504 → phaseCheck j=true :=
  joinRuns (i:=5376) (a:=64) (b:=64) seg5376_5440 seg5440_5504
private theorem seg5504_5632 : ∀ j, 5504≤j → j<5632 → phaseCheck j=true :=
  joinRuns (i:=5504) (a:=64) (b:=64) seg5504_5568 seg5568_5632
private theorem seg5632_5760 : ∀ j, 5632≤j → j<5760 → phaseCheck j=true :=
  joinRuns (i:=5632) (a:=64) (b:=64) seg5632_5696 seg5696_5760
private theorem seg5760_5888 : ∀ j, 5760≤j → j<5888 → phaseCheck j=true :=
  joinRuns (i:=5760) (a:=64) (b:=64) seg5760_5824 seg5824_5888
private theorem seg5888_6016 : ∀ j, 5888≤j → j<6016 → phaseCheck j=true :=
  joinRuns (i:=5888) (a:=64) (b:=64) seg5888_5952 seg5952_6016
private theorem seg6016_6144 : ∀ j, 6016≤j → j<6144 → phaseCheck j=true :=
  joinRuns (i:=6016) (a:=64) (b:=64) seg6016_6080 seg6080_6144
private theorem seg4096_4352 : ∀ j, 4096≤j → j<4352 → phaseCheck j=true :=
  joinRuns (i:=4096) (a:=128) (b:=128) seg4096_4224 seg4224_4352
private theorem seg4352_4608 : ∀ j, 4352≤j → j<4608 → phaseCheck j=true :=
  joinRuns (i:=4352) (a:=128) (b:=128) seg4352_4480 seg4480_4608
private theorem seg4608_4864 : ∀ j, 4608≤j → j<4864 → phaseCheck j=true :=
  joinRuns (i:=4608) (a:=128) (b:=128) seg4608_4736 seg4736_4864
private theorem seg4864_5120 : ∀ j, 4864≤j → j<5120 → phaseCheck j=true :=
  joinRuns (i:=4864) (a:=128) (b:=128) seg4864_4992 seg4992_5120
private theorem seg5120_5376 : ∀ j, 5120≤j → j<5376 → phaseCheck j=true :=
  joinRuns (i:=5120) (a:=128) (b:=128) seg5120_5248 seg5248_5376
private theorem seg5376_5632 : ∀ j, 5376≤j → j<5632 → phaseCheck j=true :=
  joinRuns (i:=5376) (a:=128) (b:=128) seg5376_5504 seg5504_5632
private theorem seg5632_5888 : ∀ j, 5632≤j → j<5888 → phaseCheck j=true :=
  joinRuns (i:=5632) (a:=128) (b:=128) seg5632_5760 seg5760_5888
private theorem seg5888_6144 : ∀ j, 5888≤j → j<6144 → phaseCheck j=true :=
  joinRuns (i:=5888) (a:=128) (b:=128) seg5888_6016 seg6016_6144
private theorem seg4096_4608 : ∀ j, 4096≤j → j<4608 → phaseCheck j=true :=
  joinRuns (i:=4096) (a:=256) (b:=256) seg4096_4352 seg4352_4608
private theorem seg4608_5120 : ∀ j, 4608≤j → j<5120 → phaseCheck j=true :=
  joinRuns (i:=4608) (a:=256) (b:=256) seg4608_4864 seg4864_5120
private theorem seg5120_5632 : ∀ j, 5120≤j → j<5632 → phaseCheck j=true :=
  joinRuns (i:=5120) (a:=256) (b:=256) seg5120_5376 seg5376_5632
private theorem seg5632_6144 : ∀ j, 5632≤j → j<6144 → phaseCheck j=true :=
  joinRuns (i:=5632) (a:=256) (b:=256) seg5632_5888 seg5888_6144
private theorem seg4096_5120 : ∀ j, 4096≤j → j<5120 → phaseCheck j=true :=
  joinRuns (i:=4096) (a:=512) (b:=512) seg4096_4608 seg4608_5120
private theorem seg5120_6144 : ∀ j, 5120≤j → j<6144 → phaseCheck j=true :=
  joinRuns (i:=5120) (a:=512) (b:=512) seg5120_5632 seg5632_6144
private theorem seg4096_6144 : ∀ j, 4096≤j → j<6144 → phaseCheck j=true :=
  joinRuns (i:=4096) (a:=1024) (b:=1024) seg4096_5120 seg5120_6144
theorem phaseStripe4096 : ∀ j, 4096≤j → j<6144 → phaseCheck j=true := seg4096_6144
end SplineGap.Dual.Witness
