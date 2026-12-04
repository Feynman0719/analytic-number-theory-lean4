import PhaseCoordinates
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SplineGap.Dual.Witness
private theorem leaf8192 : ∀ j, 8192≤j → j<8224 → phaseCheck j=true :=
  runSound phaseCheck 8192 32 (by decide +kernel)
private theorem leaf8224 : ∀ j, 8224≤j → j<8256 → phaseCheck j=true :=
  runSound phaseCheck 8224 32 (by decide +kernel)
private theorem leaf8256 : ∀ j, 8256≤j → j<8288 → phaseCheck j=true :=
  runSound phaseCheck 8256 32 (by decide +kernel)
private theorem leaf8288 : ∀ j, 8288≤j → j<8320 → phaseCheck j=true :=
  runSound phaseCheck 8288 32 (by decide +kernel)
private theorem leaf8320 : ∀ j, 8320≤j → j<8352 → phaseCheck j=true :=
  runSound phaseCheck 8320 32 (by decide +kernel)
private theorem leaf8352 : ∀ j, 8352≤j → j<8384 → phaseCheck j=true :=
  runSound phaseCheck 8352 32 (by decide +kernel)
private theorem leaf8384 : ∀ j, 8384≤j → j<8416 → phaseCheck j=true :=
  runSound phaseCheck 8384 32 (by decide +kernel)
private theorem leaf8416 : ∀ j, 8416≤j → j<8448 → phaseCheck j=true :=
  runSound phaseCheck 8416 32 (by decide +kernel)
private theorem leaf8448 : ∀ j, 8448≤j → j<8480 → phaseCheck j=true :=
  runSound phaseCheck 8448 32 (by decide +kernel)
private theorem leaf8480 : ∀ j, 8480≤j → j<8512 → phaseCheck j=true :=
  runSound phaseCheck 8480 32 (by decide +kernel)
private theorem leaf8512 : ∀ j, 8512≤j → j<8544 → phaseCheck j=true :=
  runSound phaseCheck 8512 32 (by decide +kernel)
private theorem leaf8544 : ∀ j, 8544≤j → j<8576 → phaseCheck j=true :=
  runSound phaseCheck 8544 32 (by decide +kernel)
private theorem leaf8576 : ∀ j, 8576≤j → j<8608 → phaseCheck j=true :=
  runSound phaseCheck 8576 32 (by decide +kernel)
private theorem leaf8608 : ∀ j, 8608≤j → j<8640 → phaseCheck j=true :=
  runSound phaseCheck 8608 32 (by decide +kernel)
private theorem leaf8640 : ∀ j, 8640≤j → j<8672 → phaseCheck j=true :=
  runSound phaseCheck 8640 32 (by decide +kernel)
private theorem leaf8672 : ∀ j, 8672≤j → j<8704 → phaseCheck j=true :=
  runSound phaseCheck 8672 32 (by decide +kernel)
private theorem leaf8704 : ∀ j, 8704≤j → j<8736 → phaseCheck j=true :=
  runSound phaseCheck 8704 32 (by decide +kernel)
private theorem leaf8736 : ∀ j, 8736≤j → j<8768 → phaseCheck j=true :=
  runSound phaseCheck 8736 32 (by decide +kernel)
private theorem leaf8768 : ∀ j, 8768≤j → j<8800 → phaseCheck j=true :=
  runSound phaseCheck 8768 32 (by decide +kernel)
private theorem leaf8800 : ∀ j, 8800≤j → j<8832 → phaseCheck j=true :=
  runSound phaseCheck 8800 32 (by decide +kernel)
private theorem leaf8832 : ∀ j, 8832≤j → j<8864 → phaseCheck j=true :=
  runSound phaseCheck 8832 32 (by decide +kernel)
private theorem leaf8864 : ∀ j, 8864≤j → j<8896 → phaseCheck j=true :=
  runSound phaseCheck 8864 32 (by decide +kernel)
private theorem leaf8896 : ∀ j, 8896≤j → j<8928 → phaseCheck j=true :=
  runSound phaseCheck 8896 32 (by decide +kernel)
private theorem leaf8928 : ∀ j, 8928≤j → j<8960 → phaseCheck j=true :=
  runSound phaseCheck 8928 32 (by decide +kernel)
private theorem leaf8960 : ∀ j, 8960≤j → j<8992 → phaseCheck j=true :=
  runSound phaseCheck 8960 32 (by decide +kernel)
private theorem leaf8992 : ∀ j, 8992≤j → j<9024 → phaseCheck j=true :=
  runSound phaseCheck 8992 32 (by decide +kernel)
private theorem leaf9024 : ∀ j, 9024≤j → j<9056 → phaseCheck j=true :=
  runSound phaseCheck 9024 32 (by decide +kernel)
private theorem leaf9056 : ∀ j, 9056≤j → j<9088 → phaseCheck j=true :=
  runSound phaseCheck 9056 32 (by decide +kernel)
private theorem leaf9088 : ∀ j, 9088≤j → j<9120 → phaseCheck j=true :=
  runSound phaseCheck 9088 32 (by decide +kernel)
private theorem leaf9120 : ∀ j, 9120≤j → j<9152 → phaseCheck j=true :=
  runSound phaseCheck 9120 32 (by decide +kernel)
private theorem leaf9152 : ∀ j, 9152≤j → j<9184 → phaseCheck j=true :=
  runSound phaseCheck 9152 32 (by decide +kernel)
private theorem leaf9184 : ∀ j, 9184≤j → j<9216 → phaseCheck j=true :=
  runSound phaseCheck 9184 32 (by decide +kernel)
private theorem leaf9216 : ∀ j, 9216≤j → j<9248 → phaseCheck j=true :=
  runSound phaseCheck 9216 32 (by decide +kernel)
private theorem leaf9248 : ∀ j, 9248≤j → j<9280 → phaseCheck j=true :=
  runSound phaseCheck 9248 32 (by decide +kernel)
private theorem leaf9280 : ∀ j, 9280≤j → j<9312 → phaseCheck j=true :=
  runSound phaseCheck 9280 32 (by decide +kernel)
private theorem leaf9312 : ∀ j, 9312≤j → j<9344 → phaseCheck j=true :=
  runSound phaseCheck 9312 32 (by decide +kernel)
private theorem leaf9344 : ∀ j, 9344≤j → j<9376 → phaseCheck j=true :=
  runSound phaseCheck 9344 32 (by decide +kernel)
private theorem leaf9376 : ∀ j, 9376≤j → j<9408 → phaseCheck j=true :=
  runSound phaseCheck 9376 32 (by decide +kernel)
private theorem leaf9408 : ∀ j, 9408≤j → j<9440 → phaseCheck j=true :=
  runSound phaseCheck 9408 32 (by decide +kernel)
private theorem leaf9440 : ∀ j, 9440≤j → j<9472 → phaseCheck j=true :=
  runSound phaseCheck 9440 32 (by decide +kernel)
private theorem leaf9472 : ∀ j, 9472≤j → j<9504 → phaseCheck j=true :=
  runSound phaseCheck 9472 32 (by decide +kernel)
private theorem leaf9504 : ∀ j, 9504≤j → j<9536 → phaseCheck j=true :=
  runSound phaseCheck 9504 32 (by decide +kernel)
private theorem leaf9536 : ∀ j, 9536≤j → j<9568 → phaseCheck j=true :=
  runSound phaseCheck 9536 32 (by decide +kernel)
private theorem leaf9568 : ∀ j, 9568≤j → j<9600 → phaseCheck j=true :=
  runSound phaseCheck 9568 32 (by decide +kernel)
private theorem leaf9600 : ∀ j, 9600≤j → j<9632 → phaseCheck j=true :=
  runSound phaseCheck 9600 32 (by decide +kernel)
private theorem leaf9632 : ∀ j, 9632≤j → j<9664 → phaseCheck j=true :=
  runSound phaseCheck 9632 32 (by decide +kernel)
private theorem leaf9664 : ∀ j, 9664≤j → j<9696 → phaseCheck j=true :=
  runSound phaseCheck 9664 32 (by decide +kernel)
private theorem leaf9696 : ∀ j, 9696≤j → j<9728 → phaseCheck j=true :=
  runSound phaseCheck 9696 32 (by decide +kernel)
private theorem leaf9728 : ∀ j, 9728≤j → j<9760 → phaseCheck j=true :=
  runSound phaseCheck 9728 32 (by decide +kernel)
private theorem leaf9760 : ∀ j, 9760≤j → j<9792 → phaseCheck j=true :=
  runSound phaseCheck 9760 32 (by decide +kernel)
private theorem leaf9792 : ∀ j, 9792≤j → j<9824 → phaseCheck j=true :=
  runSound phaseCheck 9792 32 (by decide +kernel)
private theorem leaf9824 : ∀ j, 9824≤j → j<9856 → phaseCheck j=true :=
  runSound phaseCheck 9824 32 (by decide +kernel)
private theorem leaf9856 : ∀ j, 9856≤j → j<9888 → phaseCheck j=true :=
  runSound phaseCheck 9856 32 (by decide +kernel)
private theorem leaf9888 : ∀ j, 9888≤j → j<9920 → phaseCheck j=true :=
  runSound phaseCheck 9888 32 (by decide +kernel)
private theorem leaf9920 : ∀ j, 9920≤j → j<9952 → phaseCheck j=true :=
  runSound phaseCheck 9920 32 (by decide +kernel)
private theorem leaf9952 : ∀ j, 9952≤j → j<9984 → phaseCheck j=true :=
  runSound phaseCheck 9952 32 (by decide +kernel)
private theorem leaf9984 : ∀ j, 9984≤j → j<10016 → phaseCheck j=true :=
  runSound phaseCheck 9984 32 (by decide +kernel)
private theorem leaf10016 : ∀ j, 10016≤j → j<10048 → phaseCheck j=true :=
  runSound phaseCheck 10016 32 (by decide +kernel)
private theorem leaf10048 : ∀ j, 10048≤j → j<10080 → phaseCheck j=true :=
  runSound phaseCheck 10048 32 (by decide +kernel)
private theorem leaf10080 : ∀ j, 10080≤j → j<10112 → phaseCheck j=true :=
  runSound phaseCheck 10080 32 (by decide +kernel)
private theorem leaf10112 : ∀ j, 10112≤j → j<10144 → phaseCheck j=true :=
  runSound phaseCheck 10112 32 (by decide +kernel)
private theorem leaf10144 : ∀ j, 10144≤j → j<10176 → phaseCheck j=true :=
  runSound phaseCheck 10144 32 (by decide +kernel)
private theorem leaf10176 : ∀ j, 10176≤j → j<10208 → phaseCheck j=true :=
  runSound phaseCheck 10176 32 (by decide +kernel)
private theorem leaf10208 : ∀ j, 10208≤j → j<10240 → phaseCheck j=true :=
  runSound phaseCheck 10208 32 (by decide +kernel)
private theorem seg8192_8256 : ∀ j, 8192≤j → j<8256 → phaseCheck j=true :=
  joinRuns (i:=8192) (a:=32) (b:=32) leaf8192 leaf8224
private theorem seg8256_8320 : ∀ j, 8256≤j → j<8320 → phaseCheck j=true :=
  joinRuns (i:=8256) (a:=32) (b:=32) leaf8256 leaf8288
private theorem seg8320_8384 : ∀ j, 8320≤j → j<8384 → phaseCheck j=true :=
  joinRuns (i:=8320) (a:=32) (b:=32) leaf8320 leaf8352
private theorem seg8384_8448 : ∀ j, 8384≤j → j<8448 → phaseCheck j=true :=
  joinRuns (i:=8384) (a:=32) (b:=32) leaf8384 leaf8416
private theorem seg8448_8512 : ∀ j, 8448≤j → j<8512 → phaseCheck j=true :=
  joinRuns (i:=8448) (a:=32) (b:=32) leaf8448 leaf8480
private theorem seg8512_8576 : ∀ j, 8512≤j → j<8576 → phaseCheck j=true :=
  joinRuns (i:=8512) (a:=32) (b:=32) leaf8512 leaf8544
private theorem seg8576_8640 : ∀ j, 8576≤j → j<8640 → phaseCheck j=true :=
  joinRuns (i:=8576) (a:=32) (b:=32) leaf8576 leaf8608
private theorem seg8640_8704 : ∀ j, 8640≤j → j<8704 → phaseCheck j=true :=
  joinRuns (i:=8640) (a:=32) (b:=32) leaf8640 leaf8672
private theorem seg8704_8768 : ∀ j, 8704≤j → j<8768 → phaseCheck j=true :=
  joinRuns (i:=8704) (a:=32) (b:=32) leaf8704 leaf8736
private theorem seg8768_8832 : ∀ j, 8768≤j → j<8832 → phaseCheck j=true :=
  joinRuns (i:=8768) (a:=32) (b:=32) leaf8768 leaf8800
private theorem seg8832_8896 : ∀ j, 8832≤j → j<8896 → phaseCheck j=true :=
  joinRuns (i:=8832) (a:=32) (b:=32) leaf8832 leaf8864
private theorem seg8896_8960 : ∀ j, 8896≤j → j<8960 → phaseCheck j=true :=
  joinRuns (i:=8896) (a:=32) (b:=32) leaf8896 leaf8928
private theorem seg8960_9024 : ∀ j, 8960≤j → j<9024 → phaseCheck j=true :=
  joinRuns (i:=8960) (a:=32) (b:=32) leaf8960 leaf8992
private theorem seg9024_9088 : ∀ j, 9024≤j → j<9088 → phaseCheck j=true :=
  joinRuns (i:=9024) (a:=32) (b:=32) leaf9024 leaf9056
private theorem seg9088_9152 : ∀ j, 9088≤j → j<9152 → phaseCheck j=true :=
  joinRuns (i:=9088) (a:=32) (b:=32) leaf9088 leaf9120
private theorem seg9152_9216 : ∀ j, 9152≤j → j<9216 → phaseCheck j=true :=
  joinRuns (i:=9152) (a:=32) (b:=32) leaf9152 leaf9184
private theorem seg9216_9280 : ∀ j, 9216≤j → j<9280 → phaseCheck j=true :=
  joinRuns (i:=9216) (a:=32) (b:=32) leaf9216 leaf9248
private theorem seg9280_9344 : ∀ j, 9280≤j → j<9344 → phaseCheck j=true :=
  joinRuns (i:=9280) (a:=32) (b:=32) leaf9280 leaf9312
private theorem seg9344_9408 : ∀ j, 9344≤j → j<9408 → phaseCheck j=true :=
  joinRuns (i:=9344) (a:=32) (b:=32) leaf9344 leaf9376
private theorem seg9408_9472 : ∀ j, 9408≤j → j<9472 → phaseCheck j=true :=
  joinRuns (i:=9408) (a:=32) (b:=32) leaf9408 leaf9440
private theorem seg9472_9536 : ∀ j, 9472≤j → j<9536 → phaseCheck j=true :=
  joinRuns (i:=9472) (a:=32) (b:=32) leaf9472 leaf9504
private theorem seg9536_9600 : ∀ j, 9536≤j → j<9600 → phaseCheck j=true :=
  joinRuns (i:=9536) (a:=32) (b:=32) leaf9536 leaf9568
private theorem seg9600_9664 : ∀ j, 9600≤j → j<9664 → phaseCheck j=true :=
  joinRuns (i:=9600) (a:=32) (b:=32) leaf9600 leaf9632
private theorem seg9664_9728 : ∀ j, 9664≤j → j<9728 → phaseCheck j=true :=
  joinRuns (i:=9664) (a:=32) (b:=32) leaf9664 leaf9696
private theorem seg9728_9792 : ∀ j, 9728≤j → j<9792 → phaseCheck j=true :=
  joinRuns (i:=9728) (a:=32) (b:=32) leaf9728 leaf9760
private theorem seg9792_9856 : ∀ j, 9792≤j → j<9856 → phaseCheck j=true :=
  joinRuns (i:=9792) (a:=32) (b:=32) leaf9792 leaf9824
private theorem seg9856_9920 : ∀ j, 9856≤j → j<9920 → phaseCheck j=true :=
  joinRuns (i:=9856) (a:=32) (b:=32) leaf9856 leaf9888
private theorem seg9920_9984 : ∀ j, 9920≤j → j<9984 → phaseCheck j=true :=
  joinRuns (i:=9920) (a:=32) (b:=32) leaf9920 leaf9952
private theorem seg9984_10048 : ∀ j, 9984≤j → j<10048 → phaseCheck j=true :=
  joinRuns (i:=9984) (a:=32) (b:=32) leaf9984 leaf10016
private theorem seg10048_10112 : ∀ j, 10048≤j → j<10112 → phaseCheck j=true :=
  joinRuns (i:=10048) (a:=32) (b:=32) leaf10048 leaf10080
private theorem seg10112_10176 : ∀ j, 10112≤j → j<10176 → phaseCheck j=true :=
  joinRuns (i:=10112) (a:=32) (b:=32) leaf10112 leaf10144
private theorem seg10176_10240 : ∀ j, 10176≤j → j<10240 → phaseCheck j=true :=
  joinRuns (i:=10176) (a:=32) (b:=32) leaf10176 leaf10208
private theorem seg8192_8320 : ∀ j, 8192≤j → j<8320 → phaseCheck j=true :=
  joinRuns (i:=8192) (a:=64) (b:=64) seg8192_8256 seg8256_8320
private theorem seg8320_8448 : ∀ j, 8320≤j → j<8448 → phaseCheck j=true :=
  joinRuns (i:=8320) (a:=64) (b:=64) seg8320_8384 seg8384_8448
private theorem seg8448_8576 : ∀ j, 8448≤j → j<8576 → phaseCheck j=true :=
  joinRuns (i:=8448) (a:=64) (b:=64) seg8448_8512 seg8512_8576
private theorem seg8576_8704 : ∀ j, 8576≤j → j<8704 → phaseCheck j=true :=
  joinRuns (i:=8576) (a:=64) (b:=64) seg8576_8640 seg8640_8704
private theorem seg8704_8832 : ∀ j, 8704≤j → j<8832 → phaseCheck j=true :=
  joinRuns (i:=8704) (a:=64) (b:=64) seg8704_8768 seg8768_8832
private theorem seg8832_8960 : ∀ j, 8832≤j → j<8960 → phaseCheck j=true :=
  joinRuns (i:=8832) (a:=64) (b:=64) seg8832_8896 seg8896_8960
private theorem seg8960_9088 : ∀ j, 8960≤j → j<9088 → phaseCheck j=true :=
  joinRuns (i:=8960) (a:=64) (b:=64) seg8960_9024 seg9024_9088
private theorem seg9088_9216 : ∀ j, 9088≤j → j<9216 → phaseCheck j=true :=
  joinRuns (i:=9088) (a:=64) (b:=64) seg9088_9152 seg9152_9216
private theorem seg9216_9344 : ∀ j, 9216≤j → j<9344 → phaseCheck j=true :=
  joinRuns (i:=9216) (a:=64) (b:=64) seg9216_9280 seg9280_9344
private theorem seg9344_9472 : ∀ j, 9344≤j → j<9472 → phaseCheck j=true :=
  joinRuns (i:=9344) (a:=64) (b:=64) seg9344_9408 seg9408_9472
private theorem seg9472_9600 : ∀ j, 9472≤j → j<9600 → phaseCheck j=true :=
  joinRuns (i:=9472) (a:=64) (b:=64) seg9472_9536 seg9536_9600
private theorem seg9600_9728 : ∀ j, 9600≤j → j<9728 → phaseCheck j=true :=
  joinRuns (i:=9600) (a:=64) (b:=64) seg9600_9664 seg9664_9728
private theorem seg9728_9856 : ∀ j, 9728≤j → j<9856 → phaseCheck j=true :=
  joinRuns (i:=9728) (a:=64) (b:=64) seg9728_9792 seg9792_9856
private theorem seg9856_9984 : ∀ j, 9856≤j → j<9984 → phaseCheck j=true :=
  joinRuns (i:=9856) (a:=64) (b:=64) seg9856_9920 seg9920_9984
private theorem seg9984_10112 : ∀ j, 9984≤j → j<10112 → phaseCheck j=true :=
  joinRuns (i:=9984) (a:=64) (b:=64) seg9984_10048 seg10048_10112
private theorem seg10112_10240 : ∀ j, 10112≤j → j<10240 → phaseCheck j=true :=
  joinRuns (i:=10112) (a:=64) (b:=64) seg10112_10176 seg10176_10240
private theorem seg8192_8448 : ∀ j, 8192≤j → j<8448 → phaseCheck j=true :=
  joinRuns (i:=8192) (a:=128) (b:=128) seg8192_8320 seg8320_8448
private theorem seg8448_8704 : ∀ j, 8448≤j → j<8704 → phaseCheck j=true :=
  joinRuns (i:=8448) (a:=128) (b:=128) seg8448_8576 seg8576_8704
private theorem seg8704_8960 : ∀ j, 8704≤j → j<8960 → phaseCheck j=true :=
  joinRuns (i:=8704) (a:=128) (b:=128) seg8704_8832 seg8832_8960
private theorem seg8960_9216 : ∀ j, 8960≤j → j<9216 → phaseCheck j=true :=
  joinRuns (i:=8960) (a:=128) (b:=128) seg8960_9088 seg9088_9216
private theorem seg9216_9472 : ∀ j, 9216≤j → j<9472 → phaseCheck j=true :=
  joinRuns (i:=9216) (a:=128) (b:=128) seg9216_9344 seg9344_9472
private theorem seg9472_9728 : ∀ j, 9472≤j → j<9728 → phaseCheck j=true :=
  joinRuns (i:=9472) (a:=128) (b:=128) seg9472_9600 seg9600_9728
private theorem seg9728_9984 : ∀ j, 9728≤j → j<9984 → phaseCheck j=true :=
  joinRuns (i:=9728) (a:=128) (b:=128) seg9728_9856 seg9856_9984
private theorem seg9984_10240 : ∀ j, 9984≤j → j<10240 → phaseCheck j=true :=
  joinRuns (i:=9984) (a:=128) (b:=128) seg9984_10112 seg10112_10240
private theorem seg8192_8704 : ∀ j, 8192≤j → j<8704 → phaseCheck j=true :=
  joinRuns (i:=8192) (a:=256) (b:=256) seg8192_8448 seg8448_8704
private theorem seg8704_9216 : ∀ j, 8704≤j → j<9216 → phaseCheck j=true :=
  joinRuns (i:=8704) (a:=256) (b:=256) seg8704_8960 seg8960_9216
private theorem seg9216_9728 : ∀ j, 9216≤j → j<9728 → phaseCheck j=true :=
  joinRuns (i:=9216) (a:=256) (b:=256) seg9216_9472 seg9472_9728
private theorem seg9728_10240 : ∀ j, 9728≤j → j<10240 → phaseCheck j=true :=
  joinRuns (i:=9728) (a:=256) (b:=256) seg9728_9984 seg9984_10240
private theorem seg8192_9216 : ∀ j, 8192≤j → j<9216 → phaseCheck j=true :=
  joinRuns (i:=8192) (a:=512) (b:=512) seg8192_8704 seg8704_9216
private theorem seg9216_10240 : ∀ j, 9216≤j → j<10240 → phaseCheck j=true :=
  joinRuns (i:=9216) (a:=512) (b:=512) seg9216_9728 seg9728_10240
private theorem seg8192_10240 : ∀ j, 8192≤j → j<10240 → phaseCheck j=true :=
  joinRuns (i:=8192) (a:=1024) (b:=1024) seg8192_9216 seg9216_10240
theorem phaseStripe8192 : ∀ j, 8192≤j → j<10240 → phaseCheck j=true := seg8192_10240
end SplineGap.Dual.Witness
