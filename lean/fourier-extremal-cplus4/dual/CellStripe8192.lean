import NodeChecks
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SplineGap.Dual.Witness
private theorem leaf8192 : ∀ j, 8192≤j → j<8208 → cellCheck j=true :=
  runSound cellCheck 8192 16 (by decide +kernel)
private theorem leaf8208 : ∀ j, 8208≤j → j<8224 → cellCheck j=true :=
  runSound cellCheck 8208 16 (by decide +kernel)
private theorem leaf8224 : ∀ j, 8224≤j → j<8240 → cellCheck j=true :=
  runSound cellCheck 8224 16 (by decide +kernel)
private theorem leaf8240 : ∀ j, 8240≤j → j<8256 → cellCheck j=true :=
  runSound cellCheck 8240 16 (by decide +kernel)
private theorem leaf8256 : ∀ j, 8256≤j → j<8272 → cellCheck j=true :=
  runSound cellCheck 8256 16 (by decide +kernel)
private theorem leaf8272 : ∀ j, 8272≤j → j<8288 → cellCheck j=true :=
  runSound cellCheck 8272 16 (by decide +kernel)
private theorem leaf8288 : ∀ j, 8288≤j → j<8304 → cellCheck j=true :=
  runSound cellCheck 8288 16 (by decide +kernel)
private theorem leaf8304 : ∀ j, 8304≤j → j<8320 → cellCheck j=true :=
  runSound cellCheck 8304 16 (by decide +kernel)
private theorem leaf8320 : ∀ j, 8320≤j → j<8336 → cellCheck j=true :=
  runSound cellCheck 8320 16 (by decide +kernel)
private theorem leaf8336 : ∀ j, 8336≤j → j<8352 → cellCheck j=true :=
  runSound cellCheck 8336 16 (by decide +kernel)
private theorem leaf8352 : ∀ j, 8352≤j → j<8368 → cellCheck j=true :=
  runSound cellCheck 8352 16 (by decide +kernel)
private theorem leaf8368 : ∀ j, 8368≤j → j<8384 → cellCheck j=true :=
  runSound cellCheck 8368 16 (by decide +kernel)
private theorem leaf8384 : ∀ j, 8384≤j → j<8400 → cellCheck j=true :=
  runSound cellCheck 8384 16 (by decide +kernel)
private theorem leaf8400 : ∀ j, 8400≤j → j<8416 → cellCheck j=true :=
  runSound cellCheck 8400 16 (by decide +kernel)
private theorem leaf8416 : ∀ j, 8416≤j → j<8432 → cellCheck j=true :=
  runSound cellCheck 8416 16 (by decide +kernel)
private theorem leaf8432 : ∀ j, 8432≤j → j<8448 → cellCheck j=true :=
  runSound cellCheck 8432 16 (by decide +kernel)
private theorem leaf8448 : ∀ j, 8448≤j → j<8464 → cellCheck j=true :=
  runSound cellCheck 8448 16 (by decide +kernel)
private theorem leaf8464 : ∀ j, 8464≤j → j<8480 → cellCheck j=true :=
  runSound cellCheck 8464 16 (by decide +kernel)
private theorem leaf8480 : ∀ j, 8480≤j → j<8496 → cellCheck j=true :=
  runSound cellCheck 8480 16 (by decide +kernel)
private theorem leaf8496 : ∀ j, 8496≤j → j<8512 → cellCheck j=true :=
  runSound cellCheck 8496 16 (by decide +kernel)
private theorem leaf8512 : ∀ j, 8512≤j → j<8528 → cellCheck j=true :=
  runSound cellCheck 8512 16 (by decide +kernel)
private theorem leaf8528 : ∀ j, 8528≤j → j<8544 → cellCheck j=true :=
  runSound cellCheck 8528 16 (by decide +kernel)
private theorem leaf8544 : ∀ j, 8544≤j → j<8560 → cellCheck j=true :=
  runSound cellCheck 8544 16 (by decide +kernel)
private theorem leaf8560 : ∀ j, 8560≤j → j<8576 → cellCheck j=true :=
  runSound cellCheck 8560 16 (by decide +kernel)
private theorem leaf8576 : ∀ j, 8576≤j → j<8592 → cellCheck j=true :=
  runSound cellCheck 8576 16 (by decide +kernel)
private theorem leaf8592 : ∀ j, 8592≤j → j<8608 → cellCheck j=true :=
  runSound cellCheck 8592 16 (by decide +kernel)
private theorem leaf8608 : ∀ j, 8608≤j → j<8624 → cellCheck j=true :=
  runSound cellCheck 8608 16 (by decide +kernel)
private theorem leaf8624 : ∀ j, 8624≤j → j<8640 → cellCheck j=true :=
  runSound cellCheck 8624 16 (by decide +kernel)
private theorem leaf8640 : ∀ j, 8640≤j → j<8656 → cellCheck j=true :=
  runSound cellCheck 8640 16 (by decide +kernel)
private theorem leaf8656 : ∀ j, 8656≤j → j<8672 → cellCheck j=true :=
  runSound cellCheck 8656 16 (by decide +kernel)
private theorem leaf8672 : ∀ j, 8672≤j → j<8688 → cellCheck j=true :=
  runSound cellCheck 8672 16 (by decide +kernel)
private theorem leaf8688 : ∀ j, 8688≤j → j<8704 → cellCheck j=true :=
  runSound cellCheck 8688 16 (by decide +kernel)
private theorem leaf8704 : ∀ j, 8704≤j → j<8720 → cellCheck j=true :=
  runSound cellCheck 8704 16 (by decide +kernel)
private theorem leaf8720 : ∀ j, 8720≤j → j<8736 → cellCheck j=true :=
  runSound cellCheck 8720 16 (by decide +kernel)
private theorem leaf8736 : ∀ j, 8736≤j → j<8752 → cellCheck j=true :=
  runSound cellCheck 8736 16 (by decide +kernel)
private theorem leaf8752 : ∀ j, 8752≤j → j<8768 → cellCheck j=true :=
  runSound cellCheck 8752 16 (by decide +kernel)
private theorem leaf8768 : ∀ j, 8768≤j → j<8784 → cellCheck j=true :=
  runSound cellCheck 8768 16 (by decide +kernel)
private theorem leaf8784 : ∀ j, 8784≤j → j<8800 → cellCheck j=true :=
  runSound cellCheck 8784 16 (by decide +kernel)
private theorem leaf8800 : ∀ j, 8800≤j → j<8816 → cellCheck j=true :=
  runSound cellCheck 8800 16 (by decide +kernel)
private theorem leaf8816 : ∀ j, 8816≤j → j<8832 → cellCheck j=true :=
  runSound cellCheck 8816 16 (by decide +kernel)
private theorem leaf8832 : ∀ j, 8832≤j → j<8848 → cellCheck j=true :=
  runSound cellCheck 8832 16 (by decide +kernel)
private theorem leaf8848 : ∀ j, 8848≤j → j<8864 → cellCheck j=true :=
  runSound cellCheck 8848 16 (by decide +kernel)
private theorem leaf8864 : ∀ j, 8864≤j → j<8880 → cellCheck j=true :=
  runSound cellCheck 8864 16 (by decide +kernel)
private theorem leaf8880 : ∀ j, 8880≤j → j<8896 → cellCheck j=true :=
  runSound cellCheck 8880 16 (by decide +kernel)
private theorem leaf8896 : ∀ j, 8896≤j → j<8912 → cellCheck j=true :=
  runSound cellCheck 8896 16 (by decide +kernel)
private theorem leaf8912 : ∀ j, 8912≤j → j<8928 → cellCheck j=true :=
  runSound cellCheck 8912 16 (by decide +kernel)
private theorem leaf8928 : ∀ j, 8928≤j → j<8944 → cellCheck j=true :=
  runSound cellCheck 8928 16 (by decide +kernel)
private theorem leaf8944 : ∀ j, 8944≤j → j<8960 → cellCheck j=true :=
  runSound cellCheck 8944 16 (by decide +kernel)
private theorem leaf8960 : ∀ j, 8960≤j → j<8976 → cellCheck j=true :=
  runSound cellCheck 8960 16 (by decide +kernel)
private theorem leaf8976 : ∀ j, 8976≤j → j<8992 → cellCheck j=true :=
  runSound cellCheck 8976 16 (by decide +kernel)
private theorem leaf8992 : ∀ j, 8992≤j → j<9008 → cellCheck j=true :=
  runSound cellCheck 8992 16 (by decide +kernel)
private theorem leaf9008 : ∀ j, 9008≤j → j<9024 → cellCheck j=true :=
  runSound cellCheck 9008 16 (by decide +kernel)
private theorem leaf9024 : ∀ j, 9024≤j → j<9040 → cellCheck j=true :=
  runSound cellCheck 9024 16 (by decide +kernel)
private theorem leaf9040 : ∀ j, 9040≤j → j<9056 → cellCheck j=true :=
  runSound cellCheck 9040 16 (by decide +kernel)
private theorem leaf9056 : ∀ j, 9056≤j → j<9072 → cellCheck j=true :=
  runSound cellCheck 9056 16 (by decide +kernel)
private theorem leaf9072 : ∀ j, 9072≤j → j<9088 → cellCheck j=true :=
  runSound cellCheck 9072 16 (by decide +kernel)
private theorem leaf9088 : ∀ j, 9088≤j → j<9104 → cellCheck j=true :=
  runSound cellCheck 9088 16 (by decide +kernel)
private theorem leaf9104 : ∀ j, 9104≤j → j<9120 → cellCheck j=true :=
  runSound cellCheck 9104 16 (by decide +kernel)
private theorem leaf9120 : ∀ j, 9120≤j → j<9136 → cellCheck j=true :=
  runSound cellCheck 9120 16 (by decide +kernel)
private theorem leaf9136 : ∀ j, 9136≤j → j<9152 → cellCheck j=true :=
  runSound cellCheck 9136 16 (by decide +kernel)
private theorem leaf9152 : ∀ j, 9152≤j → j<9168 → cellCheck j=true :=
  runSound cellCheck 9152 16 (by decide +kernel)
private theorem leaf9168 : ∀ j, 9168≤j → j<9184 → cellCheck j=true :=
  runSound cellCheck 9168 16 (by decide +kernel)
private theorem leaf9184 : ∀ j, 9184≤j → j<9200 → cellCheck j=true :=
  runSound cellCheck 9184 16 (by decide +kernel)
private theorem leaf9200 : ∀ j, 9200≤j → j<9216 → cellCheck j=true :=
  runSound cellCheck 9200 16 (by decide +kernel)
private theorem leaf9216 : ∀ j, 9216≤j → j<9232 → cellCheck j=true :=
  runSound cellCheck 9216 16 (by decide +kernel)
private theorem leaf9232 : ∀ j, 9232≤j → j<9248 → cellCheck j=true :=
  runSound cellCheck 9232 16 (by decide +kernel)
private theorem leaf9248 : ∀ j, 9248≤j → j<9264 → cellCheck j=true :=
  runSound cellCheck 9248 16 (by decide +kernel)
private theorem leaf9264 : ∀ j, 9264≤j → j<9280 → cellCheck j=true :=
  runSound cellCheck 9264 16 (by decide +kernel)
private theorem leaf9280 : ∀ j, 9280≤j → j<9296 → cellCheck j=true :=
  runSound cellCheck 9280 16 (by decide +kernel)
private theorem leaf9296 : ∀ j, 9296≤j → j<9312 → cellCheck j=true :=
  runSound cellCheck 9296 16 (by decide +kernel)
private theorem leaf9312 : ∀ j, 9312≤j → j<9328 → cellCheck j=true :=
  runSound cellCheck 9312 16 (by decide +kernel)
private theorem leaf9328 : ∀ j, 9328≤j → j<9344 → cellCheck j=true :=
  runSound cellCheck 9328 16 (by decide +kernel)
private theorem leaf9344 : ∀ j, 9344≤j → j<9360 → cellCheck j=true :=
  runSound cellCheck 9344 16 (by decide +kernel)
private theorem leaf9360 : ∀ j, 9360≤j → j<9376 → cellCheck j=true :=
  runSound cellCheck 9360 16 (by decide +kernel)
private theorem leaf9376 : ∀ j, 9376≤j → j<9392 → cellCheck j=true :=
  runSound cellCheck 9376 16 (by decide +kernel)
private theorem leaf9392 : ∀ j, 9392≤j → j<9408 → cellCheck j=true :=
  runSound cellCheck 9392 16 (by decide +kernel)
private theorem leaf9408 : ∀ j, 9408≤j → j<9424 → cellCheck j=true :=
  runSound cellCheck 9408 16 (by decide +kernel)
private theorem leaf9424 : ∀ j, 9424≤j → j<9440 → cellCheck j=true :=
  runSound cellCheck 9424 16 (by decide +kernel)
private theorem leaf9440 : ∀ j, 9440≤j → j<9456 → cellCheck j=true :=
  runSound cellCheck 9440 16 (by decide +kernel)
private theorem leaf9456 : ∀ j, 9456≤j → j<9472 → cellCheck j=true :=
  runSound cellCheck 9456 16 (by decide +kernel)
private theorem leaf9472 : ∀ j, 9472≤j → j<9488 → cellCheck j=true :=
  runSound cellCheck 9472 16 (by decide +kernel)
private theorem leaf9488 : ∀ j, 9488≤j → j<9504 → cellCheck j=true :=
  runSound cellCheck 9488 16 (by decide +kernel)
private theorem leaf9504 : ∀ j, 9504≤j → j<9520 → cellCheck j=true :=
  runSound cellCheck 9504 16 (by decide +kernel)
private theorem leaf9520 : ∀ j, 9520≤j → j<9536 → cellCheck j=true :=
  runSound cellCheck 9520 16 (by decide +kernel)
private theorem leaf9536 : ∀ j, 9536≤j → j<9552 → cellCheck j=true :=
  runSound cellCheck 9536 16 (by decide +kernel)
private theorem leaf9552 : ∀ j, 9552≤j → j<9568 → cellCheck j=true :=
  runSound cellCheck 9552 16 (by decide +kernel)
private theorem leaf9568 : ∀ j, 9568≤j → j<9584 → cellCheck j=true :=
  runSound cellCheck 9568 16 (by decide +kernel)
private theorem leaf9584 : ∀ j, 9584≤j → j<9600 → cellCheck j=true :=
  runSound cellCheck 9584 16 (by decide +kernel)
private theorem leaf9600 : ∀ j, 9600≤j → j<9616 → cellCheck j=true :=
  runSound cellCheck 9600 16 (by decide +kernel)
private theorem leaf9616 : ∀ j, 9616≤j → j<9632 → cellCheck j=true :=
  runSound cellCheck 9616 16 (by decide +kernel)
private theorem leaf9632 : ∀ j, 9632≤j → j<9648 → cellCheck j=true :=
  runSound cellCheck 9632 16 (by decide +kernel)
private theorem leaf9648 : ∀ j, 9648≤j → j<9664 → cellCheck j=true :=
  runSound cellCheck 9648 16 (by decide +kernel)
private theorem leaf9664 : ∀ j, 9664≤j → j<9680 → cellCheck j=true :=
  runSound cellCheck 9664 16 (by decide +kernel)
private theorem leaf9680 : ∀ j, 9680≤j → j<9696 → cellCheck j=true :=
  runSound cellCheck 9680 16 (by decide +kernel)
private theorem leaf9696 : ∀ j, 9696≤j → j<9712 → cellCheck j=true :=
  runSound cellCheck 9696 16 (by decide +kernel)
private theorem leaf9712 : ∀ j, 9712≤j → j<9728 → cellCheck j=true :=
  runSound cellCheck 9712 16 (by decide +kernel)
private theorem leaf9728 : ∀ j, 9728≤j → j<9744 → cellCheck j=true :=
  runSound cellCheck 9728 16 (by decide +kernel)
private theorem leaf9744 : ∀ j, 9744≤j → j<9760 → cellCheck j=true :=
  runSound cellCheck 9744 16 (by decide +kernel)
private theorem leaf9760 : ∀ j, 9760≤j → j<9776 → cellCheck j=true :=
  runSound cellCheck 9760 16 (by decide +kernel)
private theorem leaf9776 : ∀ j, 9776≤j → j<9792 → cellCheck j=true :=
  runSound cellCheck 9776 16 (by decide +kernel)
private theorem leaf9792 : ∀ j, 9792≤j → j<9808 → cellCheck j=true :=
  runSound cellCheck 9792 16 (by decide +kernel)
private theorem leaf9808 : ∀ j, 9808≤j → j<9824 → cellCheck j=true :=
  runSound cellCheck 9808 16 (by decide +kernel)
private theorem leaf9824 : ∀ j, 9824≤j → j<9840 → cellCheck j=true :=
  runSound cellCheck 9824 16 (by decide +kernel)
private theorem leaf9840 : ∀ j, 9840≤j → j<9856 → cellCheck j=true :=
  runSound cellCheck 9840 16 (by decide +kernel)
private theorem leaf9856 : ∀ j, 9856≤j → j<9872 → cellCheck j=true :=
  runSound cellCheck 9856 16 (by decide +kernel)
private theorem leaf9872 : ∀ j, 9872≤j → j<9888 → cellCheck j=true :=
  runSound cellCheck 9872 16 (by decide +kernel)
private theorem leaf9888 : ∀ j, 9888≤j → j<9904 → cellCheck j=true :=
  runSound cellCheck 9888 16 (by decide +kernel)
private theorem leaf9904 : ∀ j, 9904≤j → j<9920 → cellCheck j=true :=
  runSound cellCheck 9904 16 (by decide +kernel)
private theorem leaf9920 : ∀ j, 9920≤j → j<9936 → cellCheck j=true :=
  runSound cellCheck 9920 16 (by decide +kernel)
private theorem leaf9936 : ∀ j, 9936≤j → j<9952 → cellCheck j=true :=
  runSound cellCheck 9936 16 (by decide +kernel)
private theorem leaf9952 : ∀ j, 9952≤j → j<9968 → cellCheck j=true :=
  runSound cellCheck 9952 16 (by decide +kernel)
private theorem leaf9968 : ∀ j, 9968≤j → j<9984 → cellCheck j=true :=
  runSound cellCheck 9968 16 (by decide +kernel)
private theorem leaf9984 : ∀ j, 9984≤j → j<10000 → cellCheck j=true :=
  runSound cellCheck 9984 16 (by decide +kernel)
private theorem leaf10000 : ∀ j, 10000≤j → j<10016 → cellCheck j=true :=
  runSound cellCheck 10000 16 (by decide +kernel)
private theorem leaf10016 : ∀ j, 10016≤j → j<10032 → cellCheck j=true :=
  runSound cellCheck 10016 16 (by decide +kernel)
private theorem leaf10032 : ∀ j, 10032≤j → j<10048 → cellCheck j=true :=
  runSound cellCheck 10032 16 (by decide +kernel)
private theorem leaf10048 : ∀ j, 10048≤j → j<10064 → cellCheck j=true :=
  runSound cellCheck 10048 16 (by decide +kernel)
private theorem leaf10064 : ∀ j, 10064≤j → j<10080 → cellCheck j=true :=
  runSound cellCheck 10064 16 (by decide +kernel)
private theorem leaf10080 : ∀ j, 10080≤j → j<10096 → cellCheck j=true :=
  runSound cellCheck 10080 16 (by decide +kernel)
private theorem leaf10096 : ∀ j, 10096≤j → j<10112 → cellCheck j=true :=
  runSound cellCheck 10096 16 (by decide +kernel)
private theorem leaf10112 : ∀ j, 10112≤j → j<10128 → cellCheck j=true :=
  runSound cellCheck 10112 16 (by decide +kernel)
private theorem leaf10128 : ∀ j, 10128≤j → j<10144 → cellCheck j=true :=
  runSound cellCheck 10128 16 (by decide +kernel)
private theorem leaf10144 : ∀ j, 10144≤j → j<10160 → cellCheck j=true :=
  runSound cellCheck 10144 16 (by decide +kernel)
private theorem leaf10160 : ∀ j, 10160≤j → j<10176 → cellCheck j=true :=
  runSound cellCheck 10160 16 (by decide +kernel)
private theorem leaf10176 : ∀ j, 10176≤j → j<10192 → cellCheck j=true :=
  runSound cellCheck 10176 16 (by decide +kernel)
private theorem leaf10192 : ∀ j, 10192≤j → j<10208 → cellCheck j=true :=
  runSound cellCheck 10192 16 (by decide +kernel)
private theorem leaf10208 : ∀ j, 10208≤j → j<10224 → cellCheck j=true :=
  runSound cellCheck 10208 16 (by decide +kernel)
private theorem leaf10224 : ∀ j, 10224≤j → j<10240 → cellCheck j=true :=
  runSound cellCheck 10224 16 (by decide +kernel)
private theorem seg8192_8224 : ∀ j, 8192≤j → j<8224 → cellCheck j=true :=
  joinRuns (i:=8192) (a:=16) (b:=16) leaf8192 leaf8208
private theorem seg8224_8256 : ∀ j, 8224≤j → j<8256 → cellCheck j=true :=
  joinRuns (i:=8224) (a:=16) (b:=16) leaf8224 leaf8240
private theorem seg8256_8288 : ∀ j, 8256≤j → j<8288 → cellCheck j=true :=
  joinRuns (i:=8256) (a:=16) (b:=16) leaf8256 leaf8272
private theorem seg8288_8320 : ∀ j, 8288≤j → j<8320 → cellCheck j=true :=
  joinRuns (i:=8288) (a:=16) (b:=16) leaf8288 leaf8304
private theorem seg8320_8352 : ∀ j, 8320≤j → j<8352 → cellCheck j=true :=
  joinRuns (i:=8320) (a:=16) (b:=16) leaf8320 leaf8336
private theorem seg8352_8384 : ∀ j, 8352≤j → j<8384 → cellCheck j=true :=
  joinRuns (i:=8352) (a:=16) (b:=16) leaf8352 leaf8368
private theorem seg8384_8416 : ∀ j, 8384≤j → j<8416 → cellCheck j=true :=
  joinRuns (i:=8384) (a:=16) (b:=16) leaf8384 leaf8400
private theorem seg8416_8448 : ∀ j, 8416≤j → j<8448 → cellCheck j=true :=
  joinRuns (i:=8416) (a:=16) (b:=16) leaf8416 leaf8432
private theorem seg8448_8480 : ∀ j, 8448≤j → j<8480 → cellCheck j=true :=
  joinRuns (i:=8448) (a:=16) (b:=16) leaf8448 leaf8464
private theorem seg8480_8512 : ∀ j, 8480≤j → j<8512 → cellCheck j=true :=
  joinRuns (i:=8480) (a:=16) (b:=16) leaf8480 leaf8496
private theorem seg8512_8544 : ∀ j, 8512≤j → j<8544 → cellCheck j=true :=
  joinRuns (i:=8512) (a:=16) (b:=16) leaf8512 leaf8528
private theorem seg8544_8576 : ∀ j, 8544≤j → j<8576 → cellCheck j=true :=
  joinRuns (i:=8544) (a:=16) (b:=16) leaf8544 leaf8560
private theorem seg8576_8608 : ∀ j, 8576≤j → j<8608 → cellCheck j=true :=
  joinRuns (i:=8576) (a:=16) (b:=16) leaf8576 leaf8592
private theorem seg8608_8640 : ∀ j, 8608≤j → j<8640 → cellCheck j=true :=
  joinRuns (i:=8608) (a:=16) (b:=16) leaf8608 leaf8624
private theorem seg8640_8672 : ∀ j, 8640≤j → j<8672 → cellCheck j=true :=
  joinRuns (i:=8640) (a:=16) (b:=16) leaf8640 leaf8656
private theorem seg8672_8704 : ∀ j, 8672≤j → j<8704 → cellCheck j=true :=
  joinRuns (i:=8672) (a:=16) (b:=16) leaf8672 leaf8688
private theorem seg8704_8736 : ∀ j, 8704≤j → j<8736 → cellCheck j=true :=
  joinRuns (i:=8704) (a:=16) (b:=16) leaf8704 leaf8720
private theorem seg8736_8768 : ∀ j, 8736≤j → j<8768 → cellCheck j=true :=
  joinRuns (i:=8736) (a:=16) (b:=16) leaf8736 leaf8752
private theorem seg8768_8800 : ∀ j, 8768≤j → j<8800 → cellCheck j=true :=
  joinRuns (i:=8768) (a:=16) (b:=16) leaf8768 leaf8784
private theorem seg8800_8832 : ∀ j, 8800≤j → j<8832 → cellCheck j=true :=
  joinRuns (i:=8800) (a:=16) (b:=16) leaf8800 leaf8816
private theorem seg8832_8864 : ∀ j, 8832≤j → j<8864 → cellCheck j=true :=
  joinRuns (i:=8832) (a:=16) (b:=16) leaf8832 leaf8848
private theorem seg8864_8896 : ∀ j, 8864≤j → j<8896 → cellCheck j=true :=
  joinRuns (i:=8864) (a:=16) (b:=16) leaf8864 leaf8880
private theorem seg8896_8928 : ∀ j, 8896≤j → j<8928 → cellCheck j=true :=
  joinRuns (i:=8896) (a:=16) (b:=16) leaf8896 leaf8912
private theorem seg8928_8960 : ∀ j, 8928≤j → j<8960 → cellCheck j=true :=
  joinRuns (i:=8928) (a:=16) (b:=16) leaf8928 leaf8944
private theorem seg8960_8992 : ∀ j, 8960≤j → j<8992 → cellCheck j=true :=
  joinRuns (i:=8960) (a:=16) (b:=16) leaf8960 leaf8976
private theorem seg8992_9024 : ∀ j, 8992≤j → j<9024 → cellCheck j=true :=
  joinRuns (i:=8992) (a:=16) (b:=16) leaf8992 leaf9008
private theorem seg9024_9056 : ∀ j, 9024≤j → j<9056 → cellCheck j=true :=
  joinRuns (i:=9024) (a:=16) (b:=16) leaf9024 leaf9040
private theorem seg9056_9088 : ∀ j, 9056≤j → j<9088 → cellCheck j=true :=
  joinRuns (i:=9056) (a:=16) (b:=16) leaf9056 leaf9072
private theorem seg9088_9120 : ∀ j, 9088≤j → j<9120 → cellCheck j=true :=
  joinRuns (i:=9088) (a:=16) (b:=16) leaf9088 leaf9104
private theorem seg9120_9152 : ∀ j, 9120≤j → j<9152 → cellCheck j=true :=
  joinRuns (i:=9120) (a:=16) (b:=16) leaf9120 leaf9136
private theorem seg9152_9184 : ∀ j, 9152≤j → j<9184 → cellCheck j=true :=
  joinRuns (i:=9152) (a:=16) (b:=16) leaf9152 leaf9168
private theorem seg9184_9216 : ∀ j, 9184≤j → j<9216 → cellCheck j=true :=
  joinRuns (i:=9184) (a:=16) (b:=16) leaf9184 leaf9200
private theorem seg9216_9248 : ∀ j, 9216≤j → j<9248 → cellCheck j=true :=
  joinRuns (i:=9216) (a:=16) (b:=16) leaf9216 leaf9232
private theorem seg9248_9280 : ∀ j, 9248≤j → j<9280 → cellCheck j=true :=
  joinRuns (i:=9248) (a:=16) (b:=16) leaf9248 leaf9264
private theorem seg9280_9312 : ∀ j, 9280≤j → j<9312 → cellCheck j=true :=
  joinRuns (i:=9280) (a:=16) (b:=16) leaf9280 leaf9296
private theorem seg9312_9344 : ∀ j, 9312≤j → j<9344 → cellCheck j=true :=
  joinRuns (i:=9312) (a:=16) (b:=16) leaf9312 leaf9328
private theorem seg9344_9376 : ∀ j, 9344≤j → j<9376 → cellCheck j=true :=
  joinRuns (i:=9344) (a:=16) (b:=16) leaf9344 leaf9360
private theorem seg9376_9408 : ∀ j, 9376≤j → j<9408 → cellCheck j=true :=
  joinRuns (i:=9376) (a:=16) (b:=16) leaf9376 leaf9392
private theorem seg9408_9440 : ∀ j, 9408≤j → j<9440 → cellCheck j=true :=
  joinRuns (i:=9408) (a:=16) (b:=16) leaf9408 leaf9424
private theorem seg9440_9472 : ∀ j, 9440≤j → j<9472 → cellCheck j=true :=
  joinRuns (i:=9440) (a:=16) (b:=16) leaf9440 leaf9456
private theorem seg9472_9504 : ∀ j, 9472≤j → j<9504 → cellCheck j=true :=
  joinRuns (i:=9472) (a:=16) (b:=16) leaf9472 leaf9488
private theorem seg9504_9536 : ∀ j, 9504≤j → j<9536 → cellCheck j=true :=
  joinRuns (i:=9504) (a:=16) (b:=16) leaf9504 leaf9520
private theorem seg9536_9568 : ∀ j, 9536≤j → j<9568 → cellCheck j=true :=
  joinRuns (i:=9536) (a:=16) (b:=16) leaf9536 leaf9552
private theorem seg9568_9600 : ∀ j, 9568≤j → j<9600 → cellCheck j=true :=
  joinRuns (i:=9568) (a:=16) (b:=16) leaf9568 leaf9584
private theorem seg9600_9632 : ∀ j, 9600≤j → j<9632 → cellCheck j=true :=
  joinRuns (i:=9600) (a:=16) (b:=16) leaf9600 leaf9616
private theorem seg9632_9664 : ∀ j, 9632≤j → j<9664 → cellCheck j=true :=
  joinRuns (i:=9632) (a:=16) (b:=16) leaf9632 leaf9648
private theorem seg9664_9696 : ∀ j, 9664≤j → j<9696 → cellCheck j=true :=
  joinRuns (i:=9664) (a:=16) (b:=16) leaf9664 leaf9680
private theorem seg9696_9728 : ∀ j, 9696≤j → j<9728 → cellCheck j=true :=
  joinRuns (i:=9696) (a:=16) (b:=16) leaf9696 leaf9712
private theorem seg9728_9760 : ∀ j, 9728≤j → j<9760 → cellCheck j=true :=
  joinRuns (i:=9728) (a:=16) (b:=16) leaf9728 leaf9744
private theorem seg9760_9792 : ∀ j, 9760≤j → j<9792 → cellCheck j=true :=
  joinRuns (i:=9760) (a:=16) (b:=16) leaf9760 leaf9776
private theorem seg9792_9824 : ∀ j, 9792≤j → j<9824 → cellCheck j=true :=
  joinRuns (i:=9792) (a:=16) (b:=16) leaf9792 leaf9808
private theorem seg9824_9856 : ∀ j, 9824≤j → j<9856 → cellCheck j=true :=
  joinRuns (i:=9824) (a:=16) (b:=16) leaf9824 leaf9840
private theorem seg9856_9888 : ∀ j, 9856≤j → j<9888 → cellCheck j=true :=
  joinRuns (i:=9856) (a:=16) (b:=16) leaf9856 leaf9872
private theorem seg9888_9920 : ∀ j, 9888≤j → j<9920 → cellCheck j=true :=
  joinRuns (i:=9888) (a:=16) (b:=16) leaf9888 leaf9904
private theorem seg9920_9952 : ∀ j, 9920≤j → j<9952 → cellCheck j=true :=
  joinRuns (i:=9920) (a:=16) (b:=16) leaf9920 leaf9936
private theorem seg9952_9984 : ∀ j, 9952≤j → j<9984 → cellCheck j=true :=
  joinRuns (i:=9952) (a:=16) (b:=16) leaf9952 leaf9968
private theorem seg9984_10016 : ∀ j, 9984≤j → j<10016 → cellCheck j=true :=
  joinRuns (i:=9984) (a:=16) (b:=16) leaf9984 leaf10000
private theorem seg10016_10048 : ∀ j, 10016≤j → j<10048 → cellCheck j=true :=
  joinRuns (i:=10016) (a:=16) (b:=16) leaf10016 leaf10032
private theorem seg10048_10080 : ∀ j, 10048≤j → j<10080 → cellCheck j=true :=
  joinRuns (i:=10048) (a:=16) (b:=16) leaf10048 leaf10064
private theorem seg10080_10112 : ∀ j, 10080≤j → j<10112 → cellCheck j=true :=
  joinRuns (i:=10080) (a:=16) (b:=16) leaf10080 leaf10096
private theorem seg10112_10144 : ∀ j, 10112≤j → j<10144 → cellCheck j=true :=
  joinRuns (i:=10112) (a:=16) (b:=16) leaf10112 leaf10128
private theorem seg10144_10176 : ∀ j, 10144≤j → j<10176 → cellCheck j=true :=
  joinRuns (i:=10144) (a:=16) (b:=16) leaf10144 leaf10160
private theorem seg10176_10208 : ∀ j, 10176≤j → j<10208 → cellCheck j=true :=
  joinRuns (i:=10176) (a:=16) (b:=16) leaf10176 leaf10192
private theorem seg10208_10240 : ∀ j, 10208≤j → j<10240 → cellCheck j=true :=
  joinRuns (i:=10208) (a:=16) (b:=16) leaf10208 leaf10224
private theorem seg8192_8256 : ∀ j, 8192≤j → j<8256 → cellCheck j=true :=
  joinRuns (i:=8192) (a:=32) (b:=32) seg8192_8224 seg8224_8256
private theorem seg8256_8320 : ∀ j, 8256≤j → j<8320 → cellCheck j=true :=
  joinRuns (i:=8256) (a:=32) (b:=32) seg8256_8288 seg8288_8320
private theorem seg8320_8384 : ∀ j, 8320≤j → j<8384 → cellCheck j=true :=
  joinRuns (i:=8320) (a:=32) (b:=32) seg8320_8352 seg8352_8384
private theorem seg8384_8448 : ∀ j, 8384≤j → j<8448 → cellCheck j=true :=
  joinRuns (i:=8384) (a:=32) (b:=32) seg8384_8416 seg8416_8448
private theorem seg8448_8512 : ∀ j, 8448≤j → j<8512 → cellCheck j=true :=
  joinRuns (i:=8448) (a:=32) (b:=32) seg8448_8480 seg8480_8512
private theorem seg8512_8576 : ∀ j, 8512≤j → j<8576 → cellCheck j=true :=
  joinRuns (i:=8512) (a:=32) (b:=32) seg8512_8544 seg8544_8576
private theorem seg8576_8640 : ∀ j, 8576≤j → j<8640 → cellCheck j=true :=
  joinRuns (i:=8576) (a:=32) (b:=32) seg8576_8608 seg8608_8640
private theorem seg8640_8704 : ∀ j, 8640≤j → j<8704 → cellCheck j=true :=
  joinRuns (i:=8640) (a:=32) (b:=32) seg8640_8672 seg8672_8704
private theorem seg8704_8768 : ∀ j, 8704≤j → j<8768 → cellCheck j=true :=
  joinRuns (i:=8704) (a:=32) (b:=32) seg8704_8736 seg8736_8768
private theorem seg8768_8832 : ∀ j, 8768≤j → j<8832 → cellCheck j=true :=
  joinRuns (i:=8768) (a:=32) (b:=32) seg8768_8800 seg8800_8832
private theorem seg8832_8896 : ∀ j, 8832≤j → j<8896 → cellCheck j=true :=
  joinRuns (i:=8832) (a:=32) (b:=32) seg8832_8864 seg8864_8896
private theorem seg8896_8960 : ∀ j, 8896≤j → j<8960 → cellCheck j=true :=
  joinRuns (i:=8896) (a:=32) (b:=32) seg8896_8928 seg8928_8960
private theorem seg8960_9024 : ∀ j, 8960≤j → j<9024 → cellCheck j=true :=
  joinRuns (i:=8960) (a:=32) (b:=32) seg8960_8992 seg8992_9024
private theorem seg9024_9088 : ∀ j, 9024≤j → j<9088 → cellCheck j=true :=
  joinRuns (i:=9024) (a:=32) (b:=32) seg9024_9056 seg9056_9088
private theorem seg9088_9152 : ∀ j, 9088≤j → j<9152 → cellCheck j=true :=
  joinRuns (i:=9088) (a:=32) (b:=32) seg9088_9120 seg9120_9152
private theorem seg9152_9216 : ∀ j, 9152≤j → j<9216 → cellCheck j=true :=
  joinRuns (i:=9152) (a:=32) (b:=32) seg9152_9184 seg9184_9216
private theorem seg9216_9280 : ∀ j, 9216≤j → j<9280 → cellCheck j=true :=
  joinRuns (i:=9216) (a:=32) (b:=32) seg9216_9248 seg9248_9280
private theorem seg9280_9344 : ∀ j, 9280≤j → j<9344 → cellCheck j=true :=
  joinRuns (i:=9280) (a:=32) (b:=32) seg9280_9312 seg9312_9344
private theorem seg9344_9408 : ∀ j, 9344≤j → j<9408 → cellCheck j=true :=
  joinRuns (i:=9344) (a:=32) (b:=32) seg9344_9376 seg9376_9408
private theorem seg9408_9472 : ∀ j, 9408≤j → j<9472 → cellCheck j=true :=
  joinRuns (i:=9408) (a:=32) (b:=32) seg9408_9440 seg9440_9472
private theorem seg9472_9536 : ∀ j, 9472≤j → j<9536 → cellCheck j=true :=
  joinRuns (i:=9472) (a:=32) (b:=32) seg9472_9504 seg9504_9536
private theorem seg9536_9600 : ∀ j, 9536≤j → j<9600 → cellCheck j=true :=
  joinRuns (i:=9536) (a:=32) (b:=32) seg9536_9568 seg9568_9600
private theorem seg9600_9664 : ∀ j, 9600≤j → j<9664 → cellCheck j=true :=
  joinRuns (i:=9600) (a:=32) (b:=32) seg9600_9632 seg9632_9664
private theorem seg9664_9728 : ∀ j, 9664≤j → j<9728 → cellCheck j=true :=
  joinRuns (i:=9664) (a:=32) (b:=32) seg9664_9696 seg9696_9728
private theorem seg9728_9792 : ∀ j, 9728≤j → j<9792 → cellCheck j=true :=
  joinRuns (i:=9728) (a:=32) (b:=32) seg9728_9760 seg9760_9792
private theorem seg9792_9856 : ∀ j, 9792≤j → j<9856 → cellCheck j=true :=
  joinRuns (i:=9792) (a:=32) (b:=32) seg9792_9824 seg9824_9856
private theorem seg9856_9920 : ∀ j, 9856≤j → j<9920 → cellCheck j=true :=
  joinRuns (i:=9856) (a:=32) (b:=32) seg9856_9888 seg9888_9920
private theorem seg9920_9984 : ∀ j, 9920≤j → j<9984 → cellCheck j=true :=
  joinRuns (i:=9920) (a:=32) (b:=32) seg9920_9952 seg9952_9984
private theorem seg9984_10048 : ∀ j, 9984≤j → j<10048 → cellCheck j=true :=
  joinRuns (i:=9984) (a:=32) (b:=32) seg9984_10016 seg10016_10048
private theorem seg10048_10112 : ∀ j, 10048≤j → j<10112 → cellCheck j=true :=
  joinRuns (i:=10048) (a:=32) (b:=32) seg10048_10080 seg10080_10112
private theorem seg10112_10176 : ∀ j, 10112≤j → j<10176 → cellCheck j=true :=
  joinRuns (i:=10112) (a:=32) (b:=32) seg10112_10144 seg10144_10176
private theorem seg10176_10240 : ∀ j, 10176≤j → j<10240 → cellCheck j=true :=
  joinRuns (i:=10176) (a:=32) (b:=32) seg10176_10208 seg10208_10240
private theorem seg8192_8320 : ∀ j, 8192≤j → j<8320 → cellCheck j=true :=
  joinRuns (i:=8192) (a:=64) (b:=64) seg8192_8256 seg8256_8320
private theorem seg8320_8448 : ∀ j, 8320≤j → j<8448 → cellCheck j=true :=
  joinRuns (i:=8320) (a:=64) (b:=64) seg8320_8384 seg8384_8448
private theorem seg8448_8576 : ∀ j, 8448≤j → j<8576 → cellCheck j=true :=
  joinRuns (i:=8448) (a:=64) (b:=64) seg8448_8512 seg8512_8576
private theorem seg8576_8704 : ∀ j, 8576≤j → j<8704 → cellCheck j=true :=
  joinRuns (i:=8576) (a:=64) (b:=64) seg8576_8640 seg8640_8704
private theorem seg8704_8832 : ∀ j, 8704≤j → j<8832 → cellCheck j=true :=
  joinRuns (i:=8704) (a:=64) (b:=64) seg8704_8768 seg8768_8832
private theorem seg8832_8960 : ∀ j, 8832≤j → j<8960 → cellCheck j=true :=
  joinRuns (i:=8832) (a:=64) (b:=64) seg8832_8896 seg8896_8960
private theorem seg8960_9088 : ∀ j, 8960≤j → j<9088 → cellCheck j=true :=
  joinRuns (i:=8960) (a:=64) (b:=64) seg8960_9024 seg9024_9088
private theorem seg9088_9216 : ∀ j, 9088≤j → j<9216 → cellCheck j=true :=
  joinRuns (i:=9088) (a:=64) (b:=64) seg9088_9152 seg9152_9216
private theorem seg9216_9344 : ∀ j, 9216≤j → j<9344 → cellCheck j=true :=
  joinRuns (i:=9216) (a:=64) (b:=64) seg9216_9280 seg9280_9344
private theorem seg9344_9472 : ∀ j, 9344≤j → j<9472 → cellCheck j=true :=
  joinRuns (i:=9344) (a:=64) (b:=64) seg9344_9408 seg9408_9472
private theorem seg9472_9600 : ∀ j, 9472≤j → j<9600 → cellCheck j=true :=
  joinRuns (i:=9472) (a:=64) (b:=64) seg9472_9536 seg9536_9600
private theorem seg9600_9728 : ∀ j, 9600≤j → j<9728 → cellCheck j=true :=
  joinRuns (i:=9600) (a:=64) (b:=64) seg9600_9664 seg9664_9728
private theorem seg9728_9856 : ∀ j, 9728≤j → j<9856 → cellCheck j=true :=
  joinRuns (i:=9728) (a:=64) (b:=64) seg9728_9792 seg9792_9856
private theorem seg9856_9984 : ∀ j, 9856≤j → j<9984 → cellCheck j=true :=
  joinRuns (i:=9856) (a:=64) (b:=64) seg9856_9920 seg9920_9984
private theorem seg9984_10112 : ∀ j, 9984≤j → j<10112 → cellCheck j=true :=
  joinRuns (i:=9984) (a:=64) (b:=64) seg9984_10048 seg10048_10112
private theorem seg10112_10240 : ∀ j, 10112≤j → j<10240 → cellCheck j=true :=
  joinRuns (i:=10112) (a:=64) (b:=64) seg10112_10176 seg10176_10240
private theorem seg8192_8448 : ∀ j, 8192≤j → j<8448 → cellCheck j=true :=
  joinRuns (i:=8192) (a:=128) (b:=128) seg8192_8320 seg8320_8448
private theorem seg8448_8704 : ∀ j, 8448≤j → j<8704 → cellCheck j=true :=
  joinRuns (i:=8448) (a:=128) (b:=128) seg8448_8576 seg8576_8704
private theorem seg8704_8960 : ∀ j, 8704≤j → j<8960 → cellCheck j=true :=
  joinRuns (i:=8704) (a:=128) (b:=128) seg8704_8832 seg8832_8960
private theorem seg8960_9216 : ∀ j, 8960≤j → j<9216 → cellCheck j=true :=
  joinRuns (i:=8960) (a:=128) (b:=128) seg8960_9088 seg9088_9216
private theorem seg9216_9472 : ∀ j, 9216≤j → j<9472 → cellCheck j=true :=
  joinRuns (i:=9216) (a:=128) (b:=128) seg9216_9344 seg9344_9472
private theorem seg9472_9728 : ∀ j, 9472≤j → j<9728 → cellCheck j=true :=
  joinRuns (i:=9472) (a:=128) (b:=128) seg9472_9600 seg9600_9728
private theorem seg9728_9984 : ∀ j, 9728≤j → j<9984 → cellCheck j=true :=
  joinRuns (i:=9728) (a:=128) (b:=128) seg9728_9856 seg9856_9984
private theorem seg9984_10240 : ∀ j, 9984≤j → j<10240 → cellCheck j=true :=
  joinRuns (i:=9984) (a:=128) (b:=128) seg9984_10112 seg10112_10240
private theorem seg8192_8704 : ∀ j, 8192≤j → j<8704 → cellCheck j=true :=
  joinRuns (i:=8192) (a:=256) (b:=256) seg8192_8448 seg8448_8704
private theorem seg8704_9216 : ∀ j, 8704≤j → j<9216 → cellCheck j=true :=
  joinRuns (i:=8704) (a:=256) (b:=256) seg8704_8960 seg8960_9216
private theorem seg9216_9728 : ∀ j, 9216≤j → j<9728 → cellCheck j=true :=
  joinRuns (i:=9216) (a:=256) (b:=256) seg9216_9472 seg9472_9728
private theorem seg9728_10240 : ∀ j, 9728≤j → j<10240 → cellCheck j=true :=
  joinRuns (i:=9728) (a:=256) (b:=256) seg9728_9984 seg9984_10240
private theorem seg8192_9216 : ∀ j, 8192≤j → j<9216 → cellCheck j=true :=
  joinRuns (i:=8192) (a:=512) (b:=512) seg8192_8704 seg8704_9216
private theorem seg9216_10240 : ∀ j, 9216≤j → j<10240 → cellCheck j=true :=
  joinRuns (i:=9216) (a:=512) (b:=512) seg9216_9728 seg9728_10240
private theorem seg8192_10240 : ∀ j, 8192≤j → j<10240 → cellCheck j=true :=
  joinRuns (i:=8192) (a:=1024) (b:=1024) seg8192_9216 seg9216_10240
theorem cellStripe8192 : ∀ j, 8192≤j → j<10240 → cellCheck j=true := seg8192_10240
end SplineGap.Dual.Witness
