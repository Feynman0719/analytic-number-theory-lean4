import NodeChecks
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SplineGap.Dual.Witness
private theorem leaf4096 : ∀ j, 4096≤j → j<4112 → cellCheck j=true :=
  runSound cellCheck 4096 16 (by decide +kernel)
private theorem leaf4112 : ∀ j, 4112≤j → j<4128 → cellCheck j=true :=
  runSound cellCheck 4112 16 (by decide +kernel)
private theorem leaf4128 : ∀ j, 4128≤j → j<4144 → cellCheck j=true :=
  runSound cellCheck 4128 16 (by decide +kernel)
private theorem leaf4144 : ∀ j, 4144≤j → j<4160 → cellCheck j=true :=
  runSound cellCheck 4144 16 (by decide +kernel)
private theorem leaf4160 : ∀ j, 4160≤j → j<4176 → cellCheck j=true :=
  runSound cellCheck 4160 16 (by decide +kernel)
private theorem leaf4176 : ∀ j, 4176≤j → j<4192 → cellCheck j=true :=
  runSound cellCheck 4176 16 (by decide +kernel)
private theorem leaf4192 : ∀ j, 4192≤j → j<4208 → cellCheck j=true :=
  runSound cellCheck 4192 16 (by decide +kernel)
private theorem leaf4208 : ∀ j, 4208≤j → j<4224 → cellCheck j=true :=
  runSound cellCheck 4208 16 (by decide +kernel)
private theorem leaf4224 : ∀ j, 4224≤j → j<4240 → cellCheck j=true :=
  runSound cellCheck 4224 16 (by decide +kernel)
private theorem leaf4240 : ∀ j, 4240≤j → j<4256 → cellCheck j=true :=
  runSound cellCheck 4240 16 (by decide +kernel)
private theorem leaf4256 : ∀ j, 4256≤j → j<4272 → cellCheck j=true :=
  runSound cellCheck 4256 16 (by decide +kernel)
private theorem leaf4272 : ∀ j, 4272≤j → j<4288 → cellCheck j=true :=
  runSound cellCheck 4272 16 (by decide +kernel)
private theorem leaf4288 : ∀ j, 4288≤j → j<4304 → cellCheck j=true :=
  runSound cellCheck 4288 16 (by decide +kernel)
private theorem leaf4304 : ∀ j, 4304≤j → j<4320 → cellCheck j=true :=
  runSound cellCheck 4304 16 (by decide +kernel)
private theorem leaf4320 : ∀ j, 4320≤j → j<4336 → cellCheck j=true :=
  runSound cellCheck 4320 16 (by decide +kernel)
private theorem leaf4336 : ∀ j, 4336≤j → j<4352 → cellCheck j=true :=
  runSound cellCheck 4336 16 (by decide +kernel)
private theorem leaf4352 : ∀ j, 4352≤j → j<4368 → cellCheck j=true :=
  runSound cellCheck 4352 16 (by decide +kernel)
private theorem leaf4368 : ∀ j, 4368≤j → j<4384 → cellCheck j=true :=
  runSound cellCheck 4368 16 (by decide +kernel)
private theorem leaf4384 : ∀ j, 4384≤j → j<4400 → cellCheck j=true :=
  runSound cellCheck 4384 16 (by decide +kernel)
private theorem leaf4400 : ∀ j, 4400≤j → j<4416 → cellCheck j=true :=
  runSound cellCheck 4400 16 (by decide +kernel)
private theorem leaf4416 : ∀ j, 4416≤j → j<4432 → cellCheck j=true :=
  runSound cellCheck 4416 16 (by decide +kernel)
private theorem leaf4432 : ∀ j, 4432≤j → j<4448 → cellCheck j=true :=
  runSound cellCheck 4432 16 (by decide +kernel)
private theorem leaf4448 : ∀ j, 4448≤j → j<4464 → cellCheck j=true :=
  runSound cellCheck 4448 16 (by decide +kernel)
private theorem leaf4464 : ∀ j, 4464≤j → j<4480 → cellCheck j=true :=
  runSound cellCheck 4464 16 (by decide +kernel)
private theorem leaf4480 : ∀ j, 4480≤j → j<4496 → cellCheck j=true :=
  runSound cellCheck 4480 16 (by decide +kernel)
private theorem leaf4496 : ∀ j, 4496≤j → j<4512 → cellCheck j=true :=
  runSound cellCheck 4496 16 (by decide +kernel)
private theorem leaf4512 : ∀ j, 4512≤j → j<4528 → cellCheck j=true :=
  runSound cellCheck 4512 16 (by decide +kernel)
private theorem leaf4528 : ∀ j, 4528≤j → j<4544 → cellCheck j=true :=
  runSound cellCheck 4528 16 (by decide +kernel)
private theorem leaf4544 : ∀ j, 4544≤j → j<4560 → cellCheck j=true :=
  runSound cellCheck 4544 16 (by decide +kernel)
private theorem leaf4560 : ∀ j, 4560≤j → j<4576 → cellCheck j=true :=
  runSound cellCheck 4560 16 (by decide +kernel)
private theorem leaf4576 : ∀ j, 4576≤j → j<4592 → cellCheck j=true :=
  runSound cellCheck 4576 16 (by decide +kernel)
private theorem leaf4592 : ∀ j, 4592≤j → j<4608 → cellCheck j=true :=
  runSound cellCheck 4592 16 (by decide +kernel)
private theorem leaf4608 : ∀ j, 4608≤j → j<4624 → cellCheck j=true :=
  runSound cellCheck 4608 16 (by decide +kernel)
private theorem leaf4624 : ∀ j, 4624≤j → j<4640 → cellCheck j=true :=
  runSound cellCheck 4624 16 (by decide +kernel)
private theorem leaf4640 : ∀ j, 4640≤j → j<4656 → cellCheck j=true :=
  runSound cellCheck 4640 16 (by decide +kernel)
private theorem leaf4656 : ∀ j, 4656≤j → j<4672 → cellCheck j=true :=
  runSound cellCheck 4656 16 (by decide +kernel)
private theorem leaf4672 : ∀ j, 4672≤j → j<4688 → cellCheck j=true :=
  runSound cellCheck 4672 16 (by decide +kernel)
private theorem leaf4688 : ∀ j, 4688≤j → j<4704 → cellCheck j=true :=
  runSound cellCheck 4688 16 (by decide +kernel)
private theorem leaf4704 : ∀ j, 4704≤j → j<4720 → cellCheck j=true :=
  runSound cellCheck 4704 16 (by decide +kernel)
private theorem leaf4720 : ∀ j, 4720≤j → j<4736 → cellCheck j=true :=
  runSound cellCheck 4720 16 (by decide +kernel)
private theorem leaf4736 : ∀ j, 4736≤j → j<4752 → cellCheck j=true :=
  runSound cellCheck 4736 16 (by decide +kernel)
private theorem leaf4752 : ∀ j, 4752≤j → j<4768 → cellCheck j=true :=
  runSound cellCheck 4752 16 (by decide +kernel)
private theorem leaf4768 : ∀ j, 4768≤j → j<4784 → cellCheck j=true :=
  runSound cellCheck 4768 16 (by decide +kernel)
private theorem leaf4784 : ∀ j, 4784≤j → j<4800 → cellCheck j=true :=
  runSound cellCheck 4784 16 (by decide +kernel)
private theorem leaf4800 : ∀ j, 4800≤j → j<4816 → cellCheck j=true :=
  runSound cellCheck 4800 16 (by decide +kernel)
private theorem leaf4816 : ∀ j, 4816≤j → j<4832 → cellCheck j=true :=
  runSound cellCheck 4816 16 (by decide +kernel)
private theorem leaf4832 : ∀ j, 4832≤j → j<4848 → cellCheck j=true :=
  runSound cellCheck 4832 16 (by decide +kernel)
private theorem leaf4848 : ∀ j, 4848≤j → j<4864 → cellCheck j=true :=
  runSound cellCheck 4848 16 (by decide +kernel)
private theorem leaf4864 : ∀ j, 4864≤j → j<4880 → cellCheck j=true :=
  runSound cellCheck 4864 16 (by decide +kernel)
private theorem leaf4880 : ∀ j, 4880≤j → j<4896 → cellCheck j=true :=
  runSound cellCheck 4880 16 (by decide +kernel)
private theorem leaf4896 : ∀ j, 4896≤j → j<4912 → cellCheck j=true :=
  runSound cellCheck 4896 16 (by decide +kernel)
private theorem leaf4912 : ∀ j, 4912≤j → j<4928 → cellCheck j=true :=
  runSound cellCheck 4912 16 (by decide +kernel)
private theorem leaf4928 : ∀ j, 4928≤j → j<4944 → cellCheck j=true :=
  runSound cellCheck 4928 16 (by decide +kernel)
private theorem leaf4944 : ∀ j, 4944≤j → j<4960 → cellCheck j=true :=
  runSound cellCheck 4944 16 (by decide +kernel)
private theorem leaf4960 : ∀ j, 4960≤j → j<4976 → cellCheck j=true :=
  runSound cellCheck 4960 16 (by decide +kernel)
private theorem leaf4976 : ∀ j, 4976≤j → j<4992 → cellCheck j=true :=
  runSound cellCheck 4976 16 (by decide +kernel)
private theorem leaf4992 : ∀ j, 4992≤j → j<5008 → cellCheck j=true :=
  runSound cellCheck 4992 16 (by decide +kernel)
private theorem leaf5008 : ∀ j, 5008≤j → j<5024 → cellCheck j=true :=
  runSound cellCheck 5008 16 (by decide +kernel)
private theorem leaf5024 : ∀ j, 5024≤j → j<5040 → cellCheck j=true :=
  runSound cellCheck 5024 16 (by decide +kernel)
private theorem leaf5040 : ∀ j, 5040≤j → j<5056 → cellCheck j=true :=
  runSound cellCheck 5040 16 (by decide +kernel)
private theorem leaf5056 : ∀ j, 5056≤j → j<5072 → cellCheck j=true :=
  runSound cellCheck 5056 16 (by decide +kernel)
private theorem leaf5072 : ∀ j, 5072≤j → j<5088 → cellCheck j=true :=
  runSound cellCheck 5072 16 (by decide +kernel)
private theorem leaf5088 : ∀ j, 5088≤j → j<5104 → cellCheck j=true :=
  runSound cellCheck 5088 16 (by decide +kernel)
private theorem leaf5104 : ∀ j, 5104≤j → j<5120 → cellCheck j=true :=
  runSound cellCheck 5104 16 (by decide +kernel)
private theorem leaf5120 : ∀ j, 5120≤j → j<5136 → cellCheck j=true :=
  runSound cellCheck 5120 16 (by decide +kernel)
private theorem leaf5136 : ∀ j, 5136≤j → j<5152 → cellCheck j=true :=
  runSound cellCheck 5136 16 (by decide +kernel)
private theorem leaf5152 : ∀ j, 5152≤j → j<5168 → cellCheck j=true :=
  runSound cellCheck 5152 16 (by decide +kernel)
private theorem leaf5168 : ∀ j, 5168≤j → j<5184 → cellCheck j=true :=
  runSound cellCheck 5168 16 (by decide +kernel)
private theorem leaf5184 : ∀ j, 5184≤j → j<5200 → cellCheck j=true :=
  runSound cellCheck 5184 16 (by decide +kernel)
private theorem leaf5200 : ∀ j, 5200≤j → j<5216 → cellCheck j=true :=
  runSound cellCheck 5200 16 (by decide +kernel)
private theorem leaf5216 : ∀ j, 5216≤j → j<5232 → cellCheck j=true :=
  runSound cellCheck 5216 16 (by decide +kernel)
private theorem leaf5232 : ∀ j, 5232≤j → j<5248 → cellCheck j=true :=
  runSound cellCheck 5232 16 (by decide +kernel)
private theorem leaf5248 : ∀ j, 5248≤j → j<5264 → cellCheck j=true :=
  runSound cellCheck 5248 16 (by decide +kernel)
private theorem leaf5264 : ∀ j, 5264≤j → j<5280 → cellCheck j=true :=
  runSound cellCheck 5264 16 (by decide +kernel)
private theorem leaf5280 : ∀ j, 5280≤j → j<5296 → cellCheck j=true :=
  runSound cellCheck 5280 16 (by decide +kernel)
private theorem leaf5296 : ∀ j, 5296≤j → j<5312 → cellCheck j=true :=
  runSound cellCheck 5296 16 (by decide +kernel)
private theorem leaf5312 : ∀ j, 5312≤j → j<5328 → cellCheck j=true :=
  runSound cellCheck 5312 16 (by decide +kernel)
private theorem leaf5328 : ∀ j, 5328≤j → j<5344 → cellCheck j=true :=
  runSound cellCheck 5328 16 (by decide +kernel)
private theorem leaf5344 : ∀ j, 5344≤j → j<5360 → cellCheck j=true :=
  runSound cellCheck 5344 16 (by decide +kernel)
private theorem leaf5360 : ∀ j, 5360≤j → j<5376 → cellCheck j=true :=
  runSound cellCheck 5360 16 (by decide +kernel)
private theorem leaf5376 : ∀ j, 5376≤j → j<5392 → cellCheck j=true :=
  runSound cellCheck 5376 16 (by decide +kernel)
private theorem leaf5392 : ∀ j, 5392≤j → j<5408 → cellCheck j=true :=
  runSound cellCheck 5392 16 (by decide +kernel)
private theorem leaf5408 : ∀ j, 5408≤j → j<5424 → cellCheck j=true :=
  runSound cellCheck 5408 16 (by decide +kernel)
private theorem leaf5424 : ∀ j, 5424≤j → j<5440 → cellCheck j=true :=
  runSound cellCheck 5424 16 (by decide +kernel)
private theorem leaf5440 : ∀ j, 5440≤j → j<5456 → cellCheck j=true :=
  runSound cellCheck 5440 16 (by decide +kernel)
private theorem leaf5456 : ∀ j, 5456≤j → j<5472 → cellCheck j=true :=
  runSound cellCheck 5456 16 (by decide +kernel)
private theorem leaf5472 : ∀ j, 5472≤j → j<5488 → cellCheck j=true :=
  runSound cellCheck 5472 16 (by decide +kernel)
private theorem leaf5488 : ∀ j, 5488≤j → j<5504 → cellCheck j=true :=
  runSound cellCheck 5488 16 (by decide +kernel)
private theorem leaf5504 : ∀ j, 5504≤j → j<5520 → cellCheck j=true :=
  runSound cellCheck 5504 16 (by decide +kernel)
private theorem leaf5520 : ∀ j, 5520≤j → j<5536 → cellCheck j=true :=
  runSound cellCheck 5520 16 (by decide +kernel)
private theorem leaf5536 : ∀ j, 5536≤j → j<5552 → cellCheck j=true :=
  runSound cellCheck 5536 16 (by decide +kernel)
private theorem leaf5552 : ∀ j, 5552≤j → j<5568 → cellCheck j=true :=
  runSound cellCheck 5552 16 (by decide +kernel)
private theorem leaf5568 : ∀ j, 5568≤j → j<5584 → cellCheck j=true :=
  runSound cellCheck 5568 16 (by decide +kernel)
private theorem leaf5584 : ∀ j, 5584≤j → j<5600 → cellCheck j=true :=
  runSound cellCheck 5584 16 (by decide +kernel)
private theorem leaf5600 : ∀ j, 5600≤j → j<5616 → cellCheck j=true :=
  runSound cellCheck 5600 16 (by decide +kernel)
private theorem leaf5616 : ∀ j, 5616≤j → j<5632 → cellCheck j=true :=
  runSound cellCheck 5616 16 (by decide +kernel)
private theorem leaf5632 : ∀ j, 5632≤j → j<5648 → cellCheck j=true :=
  runSound cellCheck 5632 16 (by decide +kernel)
private theorem leaf5648 : ∀ j, 5648≤j → j<5664 → cellCheck j=true :=
  runSound cellCheck 5648 16 (by decide +kernel)
private theorem leaf5664 : ∀ j, 5664≤j → j<5680 → cellCheck j=true :=
  runSound cellCheck 5664 16 (by decide +kernel)
private theorem leaf5680 : ∀ j, 5680≤j → j<5696 → cellCheck j=true :=
  runSound cellCheck 5680 16 (by decide +kernel)
private theorem leaf5696 : ∀ j, 5696≤j → j<5712 → cellCheck j=true :=
  runSound cellCheck 5696 16 (by decide +kernel)
private theorem leaf5712 : ∀ j, 5712≤j → j<5728 → cellCheck j=true :=
  runSound cellCheck 5712 16 (by decide +kernel)
private theorem leaf5728 : ∀ j, 5728≤j → j<5744 → cellCheck j=true :=
  runSound cellCheck 5728 16 (by decide +kernel)
private theorem leaf5744 : ∀ j, 5744≤j → j<5760 → cellCheck j=true :=
  runSound cellCheck 5744 16 (by decide +kernel)
private theorem leaf5760 : ∀ j, 5760≤j → j<5776 → cellCheck j=true :=
  runSound cellCheck 5760 16 (by decide +kernel)
private theorem leaf5776 : ∀ j, 5776≤j → j<5792 → cellCheck j=true :=
  runSound cellCheck 5776 16 (by decide +kernel)
private theorem leaf5792 : ∀ j, 5792≤j → j<5808 → cellCheck j=true :=
  runSound cellCheck 5792 16 (by decide +kernel)
private theorem leaf5808 : ∀ j, 5808≤j → j<5824 → cellCheck j=true :=
  runSound cellCheck 5808 16 (by decide +kernel)
private theorem leaf5824 : ∀ j, 5824≤j → j<5840 → cellCheck j=true :=
  runSound cellCheck 5824 16 (by decide +kernel)
private theorem leaf5840 : ∀ j, 5840≤j → j<5856 → cellCheck j=true :=
  runSound cellCheck 5840 16 (by decide +kernel)
private theorem leaf5856 : ∀ j, 5856≤j → j<5872 → cellCheck j=true :=
  runSound cellCheck 5856 16 (by decide +kernel)
private theorem leaf5872 : ∀ j, 5872≤j → j<5888 → cellCheck j=true :=
  runSound cellCheck 5872 16 (by decide +kernel)
private theorem leaf5888 : ∀ j, 5888≤j → j<5904 → cellCheck j=true :=
  runSound cellCheck 5888 16 (by decide +kernel)
private theorem leaf5904 : ∀ j, 5904≤j → j<5920 → cellCheck j=true :=
  runSound cellCheck 5904 16 (by decide +kernel)
private theorem leaf5920 : ∀ j, 5920≤j → j<5936 → cellCheck j=true :=
  runSound cellCheck 5920 16 (by decide +kernel)
private theorem leaf5936 : ∀ j, 5936≤j → j<5952 → cellCheck j=true :=
  runSound cellCheck 5936 16 (by decide +kernel)
private theorem leaf5952 : ∀ j, 5952≤j → j<5968 → cellCheck j=true :=
  runSound cellCheck 5952 16 (by decide +kernel)
private theorem leaf5968 : ∀ j, 5968≤j → j<5984 → cellCheck j=true :=
  runSound cellCheck 5968 16 (by decide +kernel)
private theorem leaf5984 : ∀ j, 5984≤j → j<6000 → cellCheck j=true :=
  runSound cellCheck 5984 16 (by decide +kernel)
private theorem leaf6000 : ∀ j, 6000≤j → j<6016 → cellCheck j=true :=
  runSound cellCheck 6000 16 (by decide +kernel)
private theorem leaf6016 : ∀ j, 6016≤j → j<6032 → cellCheck j=true :=
  runSound cellCheck 6016 16 (by decide +kernel)
private theorem leaf6032 : ∀ j, 6032≤j → j<6048 → cellCheck j=true :=
  runSound cellCheck 6032 16 (by decide +kernel)
private theorem leaf6048 : ∀ j, 6048≤j → j<6064 → cellCheck j=true :=
  runSound cellCheck 6048 16 (by decide +kernel)
private theorem leaf6064 : ∀ j, 6064≤j → j<6080 → cellCheck j=true :=
  runSound cellCheck 6064 16 (by decide +kernel)
private theorem leaf6080 : ∀ j, 6080≤j → j<6096 → cellCheck j=true :=
  runSound cellCheck 6080 16 (by decide +kernel)
private theorem leaf6096 : ∀ j, 6096≤j → j<6112 → cellCheck j=true :=
  runSound cellCheck 6096 16 (by decide +kernel)
private theorem leaf6112 : ∀ j, 6112≤j → j<6128 → cellCheck j=true :=
  runSound cellCheck 6112 16 (by decide +kernel)
private theorem leaf6128 : ∀ j, 6128≤j → j<6144 → cellCheck j=true :=
  runSound cellCheck 6128 16 (by decide +kernel)
private theorem seg4096_4128 : ∀ j, 4096≤j → j<4128 → cellCheck j=true :=
  joinRuns (i:=4096) (a:=16) (b:=16) leaf4096 leaf4112
private theorem seg4128_4160 : ∀ j, 4128≤j → j<4160 → cellCheck j=true :=
  joinRuns (i:=4128) (a:=16) (b:=16) leaf4128 leaf4144
private theorem seg4160_4192 : ∀ j, 4160≤j → j<4192 → cellCheck j=true :=
  joinRuns (i:=4160) (a:=16) (b:=16) leaf4160 leaf4176
private theorem seg4192_4224 : ∀ j, 4192≤j → j<4224 → cellCheck j=true :=
  joinRuns (i:=4192) (a:=16) (b:=16) leaf4192 leaf4208
private theorem seg4224_4256 : ∀ j, 4224≤j → j<4256 → cellCheck j=true :=
  joinRuns (i:=4224) (a:=16) (b:=16) leaf4224 leaf4240
private theorem seg4256_4288 : ∀ j, 4256≤j → j<4288 → cellCheck j=true :=
  joinRuns (i:=4256) (a:=16) (b:=16) leaf4256 leaf4272
private theorem seg4288_4320 : ∀ j, 4288≤j → j<4320 → cellCheck j=true :=
  joinRuns (i:=4288) (a:=16) (b:=16) leaf4288 leaf4304
private theorem seg4320_4352 : ∀ j, 4320≤j → j<4352 → cellCheck j=true :=
  joinRuns (i:=4320) (a:=16) (b:=16) leaf4320 leaf4336
private theorem seg4352_4384 : ∀ j, 4352≤j → j<4384 → cellCheck j=true :=
  joinRuns (i:=4352) (a:=16) (b:=16) leaf4352 leaf4368
private theorem seg4384_4416 : ∀ j, 4384≤j → j<4416 → cellCheck j=true :=
  joinRuns (i:=4384) (a:=16) (b:=16) leaf4384 leaf4400
private theorem seg4416_4448 : ∀ j, 4416≤j → j<4448 → cellCheck j=true :=
  joinRuns (i:=4416) (a:=16) (b:=16) leaf4416 leaf4432
private theorem seg4448_4480 : ∀ j, 4448≤j → j<4480 → cellCheck j=true :=
  joinRuns (i:=4448) (a:=16) (b:=16) leaf4448 leaf4464
private theorem seg4480_4512 : ∀ j, 4480≤j → j<4512 → cellCheck j=true :=
  joinRuns (i:=4480) (a:=16) (b:=16) leaf4480 leaf4496
private theorem seg4512_4544 : ∀ j, 4512≤j → j<4544 → cellCheck j=true :=
  joinRuns (i:=4512) (a:=16) (b:=16) leaf4512 leaf4528
private theorem seg4544_4576 : ∀ j, 4544≤j → j<4576 → cellCheck j=true :=
  joinRuns (i:=4544) (a:=16) (b:=16) leaf4544 leaf4560
private theorem seg4576_4608 : ∀ j, 4576≤j → j<4608 → cellCheck j=true :=
  joinRuns (i:=4576) (a:=16) (b:=16) leaf4576 leaf4592
private theorem seg4608_4640 : ∀ j, 4608≤j → j<4640 → cellCheck j=true :=
  joinRuns (i:=4608) (a:=16) (b:=16) leaf4608 leaf4624
private theorem seg4640_4672 : ∀ j, 4640≤j → j<4672 → cellCheck j=true :=
  joinRuns (i:=4640) (a:=16) (b:=16) leaf4640 leaf4656
private theorem seg4672_4704 : ∀ j, 4672≤j → j<4704 → cellCheck j=true :=
  joinRuns (i:=4672) (a:=16) (b:=16) leaf4672 leaf4688
private theorem seg4704_4736 : ∀ j, 4704≤j → j<4736 → cellCheck j=true :=
  joinRuns (i:=4704) (a:=16) (b:=16) leaf4704 leaf4720
private theorem seg4736_4768 : ∀ j, 4736≤j → j<4768 → cellCheck j=true :=
  joinRuns (i:=4736) (a:=16) (b:=16) leaf4736 leaf4752
private theorem seg4768_4800 : ∀ j, 4768≤j → j<4800 → cellCheck j=true :=
  joinRuns (i:=4768) (a:=16) (b:=16) leaf4768 leaf4784
private theorem seg4800_4832 : ∀ j, 4800≤j → j<4832 → cellCheck j=true :=
  joinRuns (i:=4800) (a:=16) (b:=16) leaf4800 leaf4816
private theorem seg4832_4864 : ∀ j, 4832≤j → j<4864 → cellCheck j=true :=
  joinRuns (i:=4832) (a:=16) (b:=16) leaf4832 leaf4848
private theorem seg4864_4896 : ∀ j, 4864≤j → j<4896 → cellCheck j=true :=
  joinRuns (i:=4864) (a:=16) (b:=16) leaf4864 leaf4880
private theorem seg4896_4928 : ∀ j, 4896≤j → j<4928 → cellCheck j=true :=
  joinRuns (i:=4896) (a:=16) (b:=16) leaf4896 leaf4912
private theorem seg4928_4960 : ∀ j, 4928≤j → j<4960 → cellCheck j=true :=
  joinRuns (i:=4928) (a:=16) (b:=16) leaf4928 leaf4944
private theorem seg4960_4992 : ∀ j, 4960≤j → j<4992 → cellCheck j=true :=
  joinRuns (i:=4960) (a:=16) (b:=16) leaf4960 leaf4976
private theorem seg4992_5024 : ∀ j, 4992≤j → j<5024 → cellCheck j=true :=
  joinRuns (i:=4992) (a:=16) (b:=16) leaf4992 leaf5008
private theorem seg5024_5056 : ∀ j, 5024≤j → j<5056 → cellCheck j=true :=
  joinRuns (i:=5024) (a:=16) (b:=16) leaf5024 leaf5040
private theorem seg5056_5088 : ∀ j, 5056≤j → j<5088 → cellCheck j=true :=
  joinRuns (i:=5056) (a:=16) (b:=16) leaf5056 leaf5072
private theorem seg5088_5120 : ∀ j, 5088≤j → j<5120 → cellCheck j=true :=
  joinRuns (i:=5088) (a:=16) (b:=16) leaf5088 leaf5104
private theorem seg5120_5152 : ∀ j, 5120≤j → j<5152 → cellCheck j=true :=
  joinRuns (i:=5120) (a:=16) (b:=16) leaf5120 leaf5136
private theorem seg5152_5184 : ∀ j, 5152≤j → j<5184 → cellCheck j=true :=
  joinRuns (i:=5152) (a:=16) (b:=16) leaf5152 leaf5168
private theorem seg5184_5216 : ∀ j, 5184≤j → j<5216 → cellCheck j=true :=
  joinRuns (i:=5184) (a:=16) (b:=16) leaf5184 leaf5200
private theorem seg5216_5248 : ∀ j, 5216≤j → j<5248 → cellCheck j=true :=
  joinRuns (i:=5216) (a:=16) (b:=16) leaf5216 leaf5232
private theorem seg5248_5280 : ∀ j, 5248≤j → j<5280 → cellCheck j=true :=
  joinRuns (i:=5248) (a:=16) (b:=16) leaf5248 leaf5264
private theorem seg5280_5312 : ∀ j, 5280≤j → j<5312 → cellCheck j=true :=
  joinRuns (i:=5280) (a:=16) (b:=16) leaf5280 leaf5296
private theorem seg5312_5344 : ∀ j, 5312≤j → j<5344 → cellCheck j=true :=
  joinRuns (i:=5312) (a:=16) (b:=16) leaf5312 leaf5328
private theorem seg5344_5376 : ∀ j, 5344≤j → j<5376 → cellCheck j=true :=
  joinRuns (i:=5344) (a:=16) (b:=16) leaf5344 leaf5360
private theorem seg5376_5408 : ∀ j, 5376≤j → j<5408 → cellCheck j=true :=
  joinRuns (i:=5376) (a:=16) (b:=16) leaf5376 leaf5392
private theorem seg5408_5440 : ∀ j, 5408≤j → j<5440 → cellCheck j=true :=
  joinRuns (i:=5408) (a:=16) (b:=16) leaf5408 leaf5424
private theorem seg5440_5472 : ∀ j, 5440≤j → j<5472 → cellCheck j=true :=
  joinRuns (i:=5440) (a:=16) (b:=16) leaf5440 leaf5456
private theorem seg5472_5504 : ∀ j, 5472≤j → j<5504 → cellCheck j=true :=
  joinRuns (i:=5472) (a:=16) (b:=16) leaf5472 leaf5488
private theorem seg5504_5536 : ∀ j, 5504≤j → j<5536 → cellCheck j=true :=
  joinRuns (i:=5504) (a:=16) (b:=16) leaf5504 leaf5520
private theorem seg5536_5568 : ∀ j, 5536≤j → j<5568 → cellCheck j=true :=
  joinRuns (i:=5536) (a:=16) (b:=16) leaf5536 leaf5552
private theorem seg5568_5600 : ∀ j, 5568≤j → j<5600 → cellCheck j=true :=
  joinRuns (i:=5568) (a:=16) (b:=16) leaf5568 leaf5584
private theorem seg5600_5632 : ∀ j, 5600≤j → j<5632 → cellCheck j=true :=
  joinRuns (i:=5600) (a:=16) (b:=16) leaf5600 leaf5616
private theorem seg5632_5664 : ∀ j, 5632≤j → j<5664 → cellCheck j=true :=
  joinRuns (i:=5632) (a:=16) (b:=16) leaf5632 leaf5648
private theorem seg5664_5696 : ∀ j, 5664≤j → j<5696 → cellCheck j=true :=
  joinRuns (i:=5664) (a:=16) (b:=16) leaf5664 leaf5680
private theorem seg5696_5728 : ∀ j, 5696≤j → j<5728 → cellCheck j=true :=
  joinRuns (i:=5696) (a:=16) (b:=16) leaf5696 leaf5712
private theorem seg5728_5760 : ∀ j, 5728≤j → j<5760 → cellCheck j=true :=
  joinRuns (i:=5728) (a:=16) (b:=16) leaf5728 leaf5744
private theorem seg5760_5792 : ∀ j, 5760≤j → j<5792 → cellCheck j=true :=
  joinRuns (i:=5760) (a:=16) (b:=16) leaf5760 leaf5776
private theorem seg5792_5824 : ∀ j, 5792≤j → j<5824 → cellCheck j=true :=
  joinRuns (i:=5792) (a:=16) (b:=16) leaf5792 leaf5808
private theorem seg5824_5856 : ∀ j, 5824≤j → j<5856 → cellCheck j=true :=
  joinRuns (i:=5824) (a:=16) (b:=16) leaf5824 leaf5840
private theorem seg5856_5888 : ∀ j, 5856≤j → j<5888 → cellCheck j=true :=
  joinRuns (i:=5856) (a:=16) (b:=16) leaf5856 leaf5872
private theorem seg5888_5920 : ∀ j, 5888≤j → j<5920 → cellCheck j=true :=
  joinRuns (i:=5888) (a:=16) (b:=16) leaf5888 leaf5904
private theorem seg5920_5952 : ∀ j, 5920≤j → j<5952 → cellCheck j=true :=
  joinRuns (i:=5920) (a:=16) (b:=16) leaf5920 leaf5936
private theorem seg5952_5984 : ∀ j, 5952≤j → j<5984 → cellCheck j=true :=
  joinRuns (i:=5952) (a:=16) (b:=16) leaf5952 leaf5968
private theorem seg5984_6016 : ∀ j, 5984≤j → j<6016 → cellCheck j=true :=
  joinRuns (i:=5984) (a:=16) (b:=16) leaf5984 leaf6000
private theorem seg6016_6048 : ∀ j, 6016≤j → j<6048 → cellCheck j=true :=
  joinRuns (i:=6016) (a:=16) (b:=16) leaf6016 leaf6032
private theorem seg6048_6080 : ∀ j, 6048≤j → j<6080 → cellCheck j=true :=
  joinRuns (i:=6048) (a:=16) (b:=16) leaf6048 leaf6064
private theorem seg6080_6112 : ∀ j, 6080≤j → j<6112 → cellCheck j=true :=
  joinRuns (i:=6080) (a:=16) (b:=16) leaf6080 leaf6096
private theorem seg6112_6144 : ∀ j, 6112≤j → j<6144 → cellCheck j=true :=
  joinRuns (i:=6112) (a:=16) (b:=16) leaf6112 leaf6128
private theorem seg4096_4160 : ∀ j, 4096≤j → j<4160 → cellCheck j=true :=
  joinRuns (i:=4096) (a:=32) (b:=32) seg4096_4128 seg4128_4160
private theorem seg4160_4224 : ∀ j, 4160≤j → j<4224 → cellCheck j=true :=
  joinRuns (i:=4160) (a:=32) (b:=32) seg4160_4192 seg4192_4224
private theorem seg4224_4288 : ∀ j, 4224≤j → j<4288 → cellCheck j=true :=
  joinRuns (i:=4224) (a:=32) (b:=32) seg4224_4256 seg4256_4288
private theorem seg4288_4352 : ∀ j, 4288≤j → j<4352 → cellCheck j=true :=
  joinRuns (i:=4288) (a:=32) (b:=32) seg4288_4320 seg4320_4352
private theorem seg4352_4416 : ∀ j, 4352≤j → j<4416 → cellCheck j=true :=
  joinRuns (i:=4352) (a:=32) (b:=32) seg4352_4384 seg4384_4416
private theorem seg4416_4480 : ∀ j, 4416≤j → j<4480 → cellCheck j=true :=
  joinRuns (i:=4416) (a:=32) (b:=32) seg4416_4448 seg4448_4480
private theorem seg4480_4544 : ∀ j, 4480≤j → j<4544 → cellCheck j=true :=
  joinRuns (i:=4480) (a:=32) (b:=32) seg4480_4512 seg4512_4544
private theorem seg4544_4608 : ∀ j, 4544≤j → j<4608 → cellCheck j=true :=
  joinRuns (i:=4544) (a:=32) (b:=32) seg4544_4576 seg4576_4608
private theorem seg4608_4672 : ∀ j, 4608≤j → j<4672 → cellCheck j=true :=
  joinRuns (i:=4608) (a:=32) (b:=32) seg4608_4640 seg4640_4672
private theorem seg4672_4736 : ∀ j, 4672≤j → j<4736 → cellCheck j=true :=
  joinRuns (i:=4672) (a:=32) (b:=32) seg4672_4704 seg4704_4736
private theorem seg4736_4800 : ∀ j, 4736≤j → j<4800 → cellCheck j=true :=
  joinRuns (i:=4736) (a:=32) (b:=32) seg4736_4768 seg4768_4800
private theorem seg4800_4864 : ∀ j, 4800≤j → j<4864 → cellCheck j=true :=
  joinRuns (i:=4800) (a:=32) (b:=32) seg4800_4832 seg4832_4864
private theorem seg4864_4928 : ∀ j, 4864≤j → j<4928 → cellCheck j=true :=
  joinRuns (i:=4864) (a:=32) (b:=32) seg4864_4896 seg4896_4928
private theorem seg4928_4992 : ∀ j, 4928≤j → j<4992 → cellCheck j=true :=
  joinRuns (i:=4928) (a:=32) (b:=32) seg4928_4960 seg4960_4992
private theorem seg4992_5056 : ∀ j, 4992≤j → j<5056 → cellCheck j=true :=
  joinRuns (i:=4992) (a:=32) (b:=32) seg4992_5024 seg5024_5056
private theorem seg5056_5120 : ∀ j, 5056≤j → j<5120 → cellCheck j=true :=
  joinRuns (i:=5056) (a:=32) (b:=32) seg5056_5088 seg5088_5120
private theorem seg5120_5184 : ∀ j, 5120≤j → j<5184 → cellCheck j=true :=
  joinRuns (i:=5120) (a:=32) (b:=32) seg5120_5152 seg5152_5184
private theorem seg5184_5248 : ∀ j, 5184≤j → j<5248 → cellCheck j=true :=
  joinRuns (i:=5184) (a:=32) (b:=32) seg5184_5216 seg5216_5248
private theorem seg5248_5312 : ∀ j, 5248≤j → j<5312 → cellCheck j=true :=
  joinRuns (i:=5248) (a:=32) (b:=32) seg5248_5280 seg5280_5312
private theorem seg5312_5376 : ∀ j, 5312≤j → j<5376 → cellCheck j=true :=
  joinRuns (i:=5312) (a:=32) (b:=32) seg5312_5344 seg5344_5376
private theorem seg5376_5440 : ∀ j, 5376≤j → j<5440 → cellCheck j=true :=
  joinRuns (i:=5376) (a:=32) (b:=32) seg5376_5408 seg5408_5440
private theorem seg5440_5504 : ∀ j, 5440≤j → j<5504 → cellCheck j=true :=
  joinRuns (i:=5440) (a:=32) (b:=32) seg5440_5472 seg5472_5504
private theorem seg5504_5568 : ∀ j, 5504≤j → j<5568 → cellCheck j=true :=
  joinRuns (i:=5504) (a:=32) (b:=32) seg5504_5536 seg5536_5568
private theorem seg5568_5632 : ∀ j, 5568≤j → j<5632 → cellCheck j=true :=
  joinRuns (i:=5568) (a:=32) (b:=32) seg5568_5600 seg5600_5632
private theorem seg5632_5696 : ∀ j, 5632≤j → j<5696 → cellCheck j=true :=
  joinRuns (i:=5632) (a:=32) (b:=32) seg5632_5664 seg5664_5696
private theorem seg5696_5760 : ∀ j, 5696≤j → j<5760 → cellCheck j=true :=
  joinRuns (i:=5696) (a:=32) (b:=32) seg5696_5728 seg5728_5760
private theorem seg5760_5824 : ∀ j, 5760≤j → j<5824 → cellCheck j=true :=
  joinRuns (i:=5760) (a:=32) (b:=32) seg5760_5792 seg5792_5824
private theorem seg5824_5888 : ∀ j, 5824≤j → j<5888 → cellCheck j=true :=
  joinRuns (i:=5824) (a:=32) (b:=32) seg5824_5856 seg5856_5888
private theorem seg5888_5952 : ∀ j, 5888≤j → j<5952 → cellCheck j=true :=
  joinRuns (i:=5888) (a:=32) (b:=32) seg5888_5920 seg5920_5952
private theorem seg5952_6016 : ∀ j, 5952≤j → j<6016 → cellCheck j=true :=
  joinRuns (i:=5952) (a:=32) (b:=32) seg5952_5984 seg5984_6016
private theorem seg6016_6080 : ∀ j, 6016≤j → j<6080 → cellCheck j=true :=
  joinRuns (i:=6016) (a:=32) (b:=32) seg6016_6048 seg6048_6080
private theorem seg6080_6144 : ∀ j, 6080≤j → j<6144 → cellCheck j=true :=
  joinRuns (i:=6080) (a:=32) (b:=32) seg6080_6112 seg6112_6144
private theorem seg4096_4224 : ∀ j, 4096≤j → j<4224 → cellCheck j=true :=
  joinRuns (i:=4096) (a:=64) (b:=64) seg4096_4160 seg4160_4224
private theorem seg4224_4352 : ∀ j, 4224≤j → j<4352 → cellCheck j=true :=
  joinRuns (i:=4224) (a:=64) (b:=64) seg4224_4288 seg4288_4352
private theorem seg4352_4480 : ∀ j, 4352≤j → j<4480 → cellCheck j=true :=
  joinRuns (i:=4352) (a:=64) (b:=64) seg4352_4416 seg4416_4480
private theorem seg4480_4608 : ∀ j, 4480≤j → j<4608 → cellCheck j=true :=
  joinRuns (i:=4480) (a:=64) (b:=64) seg4480_4544 seg4544_4608
private theorem seg4608_4736 : ∀ j, 4608≤j → j<4736 → cellCheck j=true :=
  joinRuns (i:=4608) (a:=64) (b:=64) seg4608_4672 seg4672_4736
private theorem seg4736_4864 : ∀ j, 4736≤j → j<4864 → cellCheck j=true :=
  joinRuns (i:=4736) (a:=64) (b:=64) seg4736_4800 seg4800_4864
private theorem seg4864_4992 : ∀ j, 4864≤j → j<4992 → cellCheck j=true :=
  joinRuns (i:=4864) (a:=64) (b:=64) seg4864_4928 seg4928_4992
private theorem seg4992_5120 : ∀ j, 4992≤j → j<5120 → cellCheck j=true :=
  joinRuns (i:=4992) (a:=64) (b:=64) seg4992_5056 seg5056_5120
private theorem seg5120_5248 : ∀ j, 5120≤j → j<5248 → cellCheck j=true :=
  joinRuns (i:=5120) (a:=64) (b:=64) seg5120_5184 seg5184_5248
private theorem seg5248_5376 : ∀ j, 5248≤j → j<5376 → cellCheck j=true :=
  joinRuns (i:=5248) (a:=64) (b:=64) seg5248_5312 seg5312_5376
private theorem seg5376_5504 : ∀ j, 5376≤j → j<5504 → cellCheck j=true :=
  joinRuns (i:=5376) (a:=64) (b:=64) seg5376_5440 seg5440_5504
private theorem seg5504_5632 : ∀ j, 5504≤j → j<5632 → cellCheck j=true :=
  joinRuns (i:=5504) (a:=64) (b:=64) seg5504_5568 seg5568_5632
private theorem seg5632_5760 : ∀ j, 5632≤j → j<5760 → cellCheck j=true :=
  joinRuns (i:=5632) (a:=64) (b:=64) seg5632_5696 seg5696_5760
private theorem seg5760_5888 : ∀ j, 5760≤j → j<5888 → cellCheck j=true :=
  joinRuns (i:=5760) (a:=64) (b:=64) seg5760_5824 seg5824_5888
private theorem seg5888_6016 : ∀ j, 5888≤j → j<6016 → cellCheck j=true :=
  joinRuns (i:=5888) (a:=64) (b:=64) seg5888_5952 seg5952_6016
private theorem seg6016_6144 : ∀ j, 6016≤j → j<6144 → cellCheck j=true :=
  joinRuns (i:=6016) (a:=64) (b:=64) seg6016_6080 seg6080_6144
private theorem seg4096_4352 : ∀ j, 4096≤j → j<4352 → cellCheck j=true :=
  joinRuns (i:=4096) (a:=128) (b:=128) seg4096_4224 seg4224_4352
private theorem seg4352_4608 : ∀ j, 4352≤j → j<4608 → cellCheck j=true :=
  joinRuns (i:=4352) (a:=128) (b:=128) seg4352_4480 seg4480_4608
private theorem seg4608_4864 : ∀ j, 4608≤j → j<4864 → cellCheck j=true :=
  joinRuns (i:=4608) (a:=128) (b:=128) seg4608_4736 seg4736_4864
private theorem seg4864_5120 : ∀ j, 4864≤j → j<5120 → cellCheck j=true :=
  joinRuns (i:=4864) (a:=128) (b:=128) seg4864_4992 seg4992_5120
private theorem seg5120_5376 : ∀ j, 5120≤j → j<5376 → cellCheck j=true :=
  joinRuns (i:=5120) (a:=128) (b:=128) seg5120_5248 seg5248_5376
private theorem seg5376_5632 : ∀ j, 5376≤j → j<5632 → cellCheck j=true :=
  joinRuns (i:=5376) (a:=128) (b:=128) seg5376_5504 seg5504_5632
private theorem seg5632_5888 : ∀ j, 5632≤j → j<5888 → cellCheck j=true :=
  joinRuns (i:=5632) (a:=128) (b:=128) seg5632_5760 seg5760_5888
private theorem seg5888_6144 : ∀ j, 5888≤j → j<6144 → cellCheck j=true :=
  joinRuns (i:=5888) (a:=128) (b:=128) seg5888_6016 seg6016_6144
private theorem seg4096_4608 : ∀ j, 4096≤j → j<4608 → cellCheck j=true :=
  joinRuns (i:=4096) (a:=256) (b:=256) seg4096_4352 seg4352_4608
private theorem seg4608_5120 : ∀ j, 4608≤j → j<5120 → cellCheck j=true :=
  joinRuns (i:=4608) (a:=256) (b:=256) seg4608_4864 seg4864_5120
private theorem seg5120_5632 : ∀ j, 5120≤j → j<5632 → cellCheck j=true :=
  joinRuns (i:=5120) (a:=256) (b:=256) seg5120_5376 seg5376_5632
private theorem seg5632_6144 : ∀ j, 5632≤j → j<6144 → cellCheck j=true :=
  joinRuns (i:=5632) (a:=256) (b:=256) seg5632_5888 seg5888_6144
private theorem seg4096_5120 : ∀ j, 4096≤j → j<5120 → cellCheck j=true :=
  joinRuns (i:=4096) (a:=512) (b:=512) seg4096_4608 seg4608_5120
private theorem seg5120_6144 : ∀ j, 5120≤j → j<6144 → cellCheck j=true :=
  joinRuns (i:=5120) (a:=512) (b:=512) seg5120_5632 seg5632_6144
private theorem seg4096_6144 : ∀ j, 4096≤j → j<6144 → cellCheck j=true :=
  joinRuns (i:=4096) (a:=1024) (b:=1024) seg4096_5120 seg5120_6144
theorem cellStripe4096 : ∀ j, 4096≤j → j<6144 → cellCheck j=true := seg4096_6144
end SplineGap.Dual.Witness
