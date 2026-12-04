import NodeChecks
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SplineGap.Dual.Witness
private theorem leaf16384 : ∀ j, 16384≤j → j<16400 → cellCheck j=true :=
  runSound cellCheck 16384 16 (by decide +kernel)
private theorem leaf16400 : ∀ j, 16400≤j → j<16416 → cellCheck j=true :=
  runSound cellCheck 16400 16 (by decide +kernel)
private theorem leaf16416 : ∀ j, 16416≤j → j<16432 → cellCheck j=true :=
  runSound cellCheck 16416 16 (by decide +kernel)
private theorem leaf16432 : ∀ j, 16432≤j → j<16448 → cellCheck j=true :=
  runSound cellCheck 16432 16 (by decide +kernel)
private theorem leaf16448 : ∀ j, 16448≤j → j<16464 → cellCheck j=true :=
  runSound cellCheck 16448 16 (by decide +kernel)
private theorem leaf16464 : ∀ j, 16464≤j → j<16480 → cellCheck j=true :=
  runSound cellCheck 16464 16 (by decide +kernel)
private theorem leaf16480 : ∀ j, 16480≤j → j<16496 → cellCheck j=true :=
  runSound cellCheck 16480 16 (by decide +kernel)
private theorem leaf16496 : ∀ j, 16496≤j → j<16512 → cellCheck j=true :=
  runSound cellCheck 16496 16 (by decide +kernel)
private theorem leaf16512 : ∀ j, 16512≤j → j<16528 → cellCheck j=true :=
  runSound cellCheck 16512 16 (by decide +kernel)
private theorem leaf16528 : ∀ j, 16528≤j → j<16544 → cellCheck j=true :=
  runSound cellCheck 16528 16 (by decide +kernel)
private theorem leaf16544 : ∀ j, 16544≤j → j<16560 → cellCheck j=true :=
  runSound cellCheck 16544 16 (by decide +kernel)
private theorem leaf16560 : ∀ j, 16560≤j → j<16576 → cellCheck j=true :=
  runSound cellCheck 16560 16 (by decide +kernel)
private theorem leaf16576 : ∀ j, 16576≤j → j<16592 → cellCheck j=true :=
  runSound cellCheck 16576 16 (by decide +kernel)
private theorem leaf16592 : ∀ j, 16592≤j → j<16608 → cellCheck j=true :=
  runSound cellCheck 16592 16 (by decide +kernel)
private theorem leaf16608 : ∀ j, 16608≤j → j<16624 → cellCheck j=true :=
  runSound cellCheck 16608 16 (by decide +kernel)
private theorem leaf16624 : ∀ j, 16624≤j → j<16640 → cellCheck j=true :=
  runSound cellCheck 16624 16 (by decide +kernel)
private theorem leaf16640 : ∀ j, 16640≤j → j<16656 → cellCheck j=true :=
  runSound cellCheck 16640 16 (by decide +kernel)
private theorem leaf16656 : ∀ j, 16656≤j → j<16672 → cellCheck j=true :=
  runSound cellCheck 16656 16 (by decide +kernel)
private theorem leaf16672 : ∀ j, 16672≤j → j<16688 → cellCheck j=true :=
  runSound cellCheck 16672 16 (by decide +kernel)
private theorem leaf16688 : ∀ j, 16688≤j → j<16704 → cellCheck j=true :=
  runSound cellCheck 16688 16 (by decide +kernel)
private theorem leaf16704 : ∀ j, 16704≤j → j<16720 → cellCheck j=true :=
  runSound cellCheck 16704 16 (by decide +kernel)
private theorem leaf16720 : ∀ j, 16720≤j → j<16736 → cellCheck j=true :=
  runSound cellCheck 16720 16 (by decide +kernel)
private theorem leaf16736 : ∀ j, 16736≤j → j<16752 → cellCheck j=true :=
  runSound cellCheck 16736 16 (by decide +kernel)
private theorem leaf16752 : ∀ j, 16752≤j → j<16768 → cellCheck j=true :=
  runSound cellCheck 16752 16 (by decide +kernel)
private theorem leaf16768 : ∀ j, 16768≤j → j<16784 → cellCheck j=true :=
  runSound cellCheck 16768 16 (by decide +kernel)
private theorem leaf16784 : ∀ j, 16784≤j → j<16800 → cellCheck j=true :=
  runSound cellCheck 16784 16 (by decide +kernel)
private theorem leaf16800 : ∀ j, 16800≤j → j<16816 → cellCheck j=true :=
  runSound cellCheck 16800 16 (by decide +kernel)
private theorem leaf16816 : ∀ j, 16816≤j → j<16832 → cellCheck j=true :=
  runSound cellCheck 16816 16 (by decide +kernel)
private theorem leaf16832 : ∀ j, 16832≤j → j<16848 → cellCheck j=true :=
  runSound cellCheck 16832 16 (by decide +kernel)
private theorem leaf16848 : ∀ j, 16848≤j → j<16864 → cellCheck j=true :=
  runSound cellCheck 16848 16 (by decide +kernel)
private theorem leaf16864 : ∀ j, 16864≤j → j<16880 → cellCheck j=true :=
  runSound cellCheck 16864 16 (by decide +kernel)
private theorem leaf16880 : ∀ j, 16880≤j → j<16896 → cellCheck j=true :=
  runSound cellCheck 16880 16 (by decide +kernel)
private theorem leaf16896 : ∀ j, 16896≤j → j<16912 → cellCheck j=true :=
  runSound cellCheck 16896 16 (by decide +kernel)
private theorem leaf16912 : ∀ j, 16912≤j → j<16928 → cellCheck j=true :=
  runSound cellCheck 16912 16 (by decide +kernel)
private theorem leaf16928 : ∀ j, 16928≤j → j<16944 → cellCheck j=true :=
  runSound cellCheck 16928 16 (by decide +kernel)
private theorem leaf16944 : ∀ j, 16944≤j → j<16960 → cellCheck j=true :=
  runSound cellCheck 16944 16 (by decide +kernel)
private theorem leaf16960 : ∀ j, 16960≤j → j<16976 → cellCheck j=true :=
  runSound cellCheck 16960 16 (by decide +kernel)
private theorem leaf16976 : ∀ j, 16976≤j → j<16992 → cellCheck j=true :=
  runSound cellCheck 16976 16 (by decide +kernel)
private theorem leaf16992 : ∀ j, 16992≤j → j<17008 → cellCheck j=true :=
  runSound cellCheck 16992 16 (by decide +kernel)
private theorem leaf17008 : ∀ j, 17008≤j → j<17024 → cellCheck j=true :=
  runSound cellCheck 17008 16 (by decide +kernel)
private theorem leaf17024 : ∀ j, 17024≤j → j<17040 → cellCheck j=true :=
  runSound cellCheck 17024 16 (by decide +kernel)
private theorem leaf17040 : ∀ j, 17040≤j → j<17056 → cellCheck j=true :=
  runSound cellCheck 17040 16 (by decide +kernel)
private theorem leaf17056 : ∀ j, 17056≤j → j<17072 → cellCheck j=true :=
  runSound cellCheck 17056 16 (by decide +kernel)
private theorem leaf17072 : ∀ j, 17072≤j → j<17088 → cellCheck j=true :=
  runSound cellCheck 17072 16 (by decide +kernel)
private theorem leaf17088 : ∀ j, 17088≤j → j<17104 → cellCheck j=true :=
  runSound cellCheck 17088 16 (by decide +kernel)
private theorem leaf17104 : ∀ j, 17104≤j → j<17120 → cellCheck j=true :=
  runSound cellCheck 17104 16 (by decide +kernel)
private theorem leaf17120 : ∀ j, 17120≤j → j<17136 → cellCheck j=true :=
  runSound cellCheck 17120 16 (by decide +kernel)
private theorem leaf17136 : ∀ j, 17136≤j → j<17152 → cellCheck j=true :=
  runSound cellCheck 17136 16 (by decide +kernel)
private theorem leaf17152 : ∀ j, 17152≤j → j<17168 → cellCheck j=true :=
  runSound cellCheck 17152 16 (by decide +kernel)
private theorem leaf17168 : ∀ j, 17168≤j → j<17184 → cellCheck j=true :=
  runSound cellCheck 17168 16 (by decide +kernel)
private theorem leaf17184 : ∀ j, 17184≤j → j<17200 → cellCheck j=true :=
  runSound cellCheck 17184 16 (by decide +kernel)
private theorem leaf17200 : ∀ j, 17200≤j → j<17216 → cellCheck j=true :=
  runSound cellCheck 17200 16 (by decide +kernel)
private theorem leaf17216 : ∀ j, 17216≤j → j<17232 → cellCheck j=true :=
  runSound cellCheck 17216 16 (by decide +kernel)
private theorem leaf17232 : ∀ j, 17232≤j → j<17248 → cellCheck j=true :=
  runSound cellCheck 17232 16 (by decide +kernel)
private theorem leaf17248 : ∀ j, 17248≤j → j<17264 → cellCheck j=true :=
  runSound cellCheck 17248 16 (by decide +kernel)
private theorem leaf17264 : ∀ j, 17264≤j → j<17280 → cellCheck j=true :=
  runSound cellCheck 17264 16 (by decide +kernel)
private theorem leaf17280 : ∀ j, 17280≤j → j<17296 → cellCheck j=true :=
  runSound cellCheck 17280 16 (by decide +kernel)
private theorem leaf17296 : ∀ j, 17296≤j → j<17312 → cellCheck j=true :=
  runSound cellCheck 17296 16 (by decide +kernel)
private theorem leaf17312 : ∀ j, 17312≤j → j<17328 → cellCheck j=true :=
  runSound cellCheck 17312 16 (by decide +kernel)
private theorem leaf17328 : ∀ j, 17328≤j → j<17344 → cellCheck j=true :=
  runSound cellCheck 17328 16 (by decide +kernel)
private theorem leaf17344 : ∀ j, 17344≤j → j<17360 → cellCheck j=true :=
  runSound cellCheck 17344 16 (by decide +kernel)
private theorem leaf17360 : ∀ j, 17360≤j → j<17376 → cellCheck j=true :=
  runSound cellCheck 17360 16 (by decide +kernel)
private theorem leaf17376 : ∀ j, 17376≤j → j<17392 → cellCheck j=true :=
  runSound cellCheck 17376 16 (by decide +kernel)
private theorem leaf17392 : ∀ j, 17392≤j → j<17408 → cellCheck j=true :=
  runSound cellCheck 17392 16 (by decide +kernel)
private theorem leaf17408 : ∀ j, 17408≤j → j<17424 → cellCheck j=true :=
  runSound cellCheck 17408 16 (by decide +kernel)
private theorem leaf17424 : ∀ j, 17424≤j → j<17440 → cellCheck j=true :=
  runSound cellCheck 17424 16 (by decide +kernel)
private theorem leaf17440 : ∀ j, 17440≤j → j<17456 → cellCheck j=true :=
  runSound cellCheck 17440 16 (by decide +kernel)
private theorem leaf17456 : ∀ j, 17456≤j → j<17472 → cellCheck j=true :=
  runSound cellCheck 17456 16 (by decide +kernel)
private theorem leaf17472 : ∀ j, 17472≤j → j<17488 → cellCheck j=true :=
  runSound cellCheck 17472 16 (by decide +kernel)
private theorem leaf17488 : ∀ j, 17488≤j → j<17504 → cellCheck j=true :=
  runSound cellCheck 17488 16 (by decide +kernel)
private theorem leaf17504 : ∀ j, 17504≤j → j<17520 → cellCheck j=true :=
  runSound cellCheck 17504 16 (by decide +kernel)
private theorem leaf17520 : ∀ j, 17520≤j → j<17536 → cellCheck j=true :=
  runSound cellCheck 17520 16 (by decide +kernel)
private theorem leaf17536 : ∀ j, 17536≤j → j<17552 → cellCheck j=true :=
  runSound cellCheck 17536 16 (by decide +kernel)
private theorem leaf17552 : ∀ j, 17552≤j → j<17568 → cellCheck j=true :=
  runSound cellCheck 17552 16 (by decide +kernel)
private theorem leaf17568 : ∀ j, 17568≤j → j<17584 → cellCheck j=true :=
  runSound cellCheck 17568 16 (by decide +kernel)
private theorem leaf17584 : ∀ j, 17584≤j → j<17600 → cellCheck j=true :=
  runSound cellCheck 17584 16 (by decide +kernel)
private theorem leaf17600 : ∀ j, 17600≤j → j<17616 → cellCheck j=true :=
  runSound cellCheck 17600 16 (by decide +kernel)
private theorem leaf17616 : ∀ j, 17616≤j → j<17632 → cellCheck j=true :=
  runSound cellCheck 17616 16 (by decide +kernel)
private theorem leaf17632 : ∀ j, 17632≤j → j<17648 → cellCheck j=true :=
  runSound cellCheck 17632 16 (by decide +kernel)
private theorem leaf17648 : ∀ j, 17648≤j → j<17664 → cellCheck j=true :=
  runSound cellCheck 17648 16 (by decide +kernel)
private theorem leaf17664 : ∀ j, 17664≤j → j<17680 → cellCheck j=true :=
  runSound cellCheck 17664 16 (by decide +kernel)
private theorem leaf17680 : ∀ j, 17680≤j → j<17696 → cellCheck j=true :=
  runSound cellCheck 17680 16 (by decide +kernel)
private theorem leaf17696 : ∀ j, 17696≤j → j<17712 → cellCheck j=true :=
  runSound cellCheck 17696 16 (by decide +kernel)
private theorem leaf17712 : ∀ j, 17712≤j → j<17728 → cellCheck j=true :=
  runSound cellCheck 17712 16 (by decide +kernel)
private theorem leaf17728 : ∀ j, 17728≤j → j<17744 → cellCheck j=true :=
  runSound cellCheck 17728 16 (by decide +kernel)
private theorem leaf17744 : ∀ j, 17744≤j → j<17760 → cellCheck j=true :=
  runSound cellCheck 17744 16 (by decide +kernel)
private theorem leaf17760 : ∀ j, 17760≤j → j<17776 → cellCheck j=true :=
  runSound cellCheck 17760 16 (by decide +kernel)
private theorem leaf17776 : ∀ j, 17776≤j → j<17792 → cellCheck j=true :=
  runSound cellCheck 17776 16 (by decide +kernel)
private theorem leaf17792 : ∀ j, 17792≤j → j<17808 → cellCheck j=true :=
  runSound cellCheck 17792 16 (by decide +kernel)
private theorem leaf17808 : ∀ j, 17808≤j → j<17824 → cellCheck j=true :=
  runSound cellCheck 17808 16 (by decide +kernel)
private theorem leaf17824 : ∀ j, 17824≤j → j<17840 → cellCheck j=true :=
  runSound cellCheck 17824 16 (by decide +kernel)
private theorem leaf17840 : ∀ j, 17840≤j → j<17856 → cellCheck j=true :=
  runSound cellCheck 17840 16 (by decide +kernel)
private theorem leaf17856 : ∀ j, 17856≤j → j<17872 → cellCheck j=true :=
  runSound cellCheck 17856 16 (by decide +kernel)
private theorem leaf17872 : ∀ j, 17872≤j → j<17888 → cellCheck j=true :=
  runSound cellCheck 17872 16 (by decide +kernel)
private theorem leaf17888 : ∀ j, 17888≤j → j<17904 → cellCheck j=true :=
  runSound cellCheck 17888 16 (by decide +kernel)
private theorem leaf17904 : ∀ j, 17904≤j → j<17920 → cellCheck j=true :=
  runSound cellCheck 17904 16 (by decide +kernel)
private theorem leaf17920 : ∀ j, 17920≤j → j<17936 → cellCheck j=true :=
  runSound cellCheck 17920 16 (by decide +kernel)
private theorem leaf17936 : ∀ j, 17936≤j → j<17952 → cellCheck j=true :=
  runSound cellCheck 17936 16 (by decide +kernel)
private theorem leaf17952 : ∀ j, 17952≤j → j<17968 → cellCheck j=true :=
  runSound cellCheck 17952 16 (by decide +kernel)
private theorem leaf17968 : ∀ j, 17968≤j → j<17984 → cellCheck j=true :=
  runSound cellCheck 17968 16 (by decide +kernel)
private theorem leaf17984 : ∀ j, 17984≤j → j<18000 → cellCheck j=true :=
  runSound cellCheck 17984 16 (by decide +kernel)
private theorem leaf18000 : ∀ j, 18000≤j → j<18016 → cellCheck j=true :=
  runSound cellCheck 18000 16 (by decide +kernel)
private theorem leaf18016 : ∀ j, 18016≤j → j<18032 → cellCheck j=true :=
  runSound cellCheck 18016 16 (by decide +kernel)
private theorem leaf18032 : ∀ j, 18032≤j → j<18048 → cellCheck j=true :=
  runSound cellCheck 18032 16 (by decide +kernel)
private theorem leaf18048 : ∀ j, 18048≤j → j<18064 → cellCheck j=true :=
  runSound cellCheck 18048 16 (by decide +kernel)
private theorem leaf18064 : ∀ j, 18064≤j → j<18080 → cellCheck j=true :=
  runSound cellCheck 18064 16 (by decide +kernel)
private theorem leaf18080 : ∀ j, 18080≤j → j<18096 → cellCheck j=true :=
  runSound cellCheck 18080 16 (by decide +kernel)
private theorem leaf18096 : ∀ j, 18096≤j → j<18112 → cellCheck j=true :=
  runSound cellCheck 18096 16 (by decide +kernel)
private theorem leaf18112 : ∀ j, 18112≤j → j<18128 → cellCheck j=true :=
  runSound cellCheck 18112 16 (by decide +kernel)
private theorem leaf18128 : ∀ j, 18128≤j → j<18144 → cellCheck j=true :=
  runSound cellCheck 18128 16 (by decide +kernel)
private theorem leaf18144 : ∀ j, 18144≤j → j<18160 → cellCheck j=true :=
  runSound cellCheck 18144 16 (by decide +kernel)
private theorem leaf18160 : ∀ j, 18160≤j → j<18176 → cellCheck j=true :=
  runSound cellCheck 18160 16 (by decide +kernel)
private theorem leaf18176 : ∀ j, 18176≤j → j<18192 → cellCheck j=true :=
  runSound cellCheck 18176 16 (by decide +kernel)
private theorem leaf18192 : ∀ j, 18192≤j → j<18208 → cellCheck j=true :=
  runSound cellCheck 18192 16 (by decide +kernel)
private theorem leaf18208 : ∀ j, 18208≤j → j<18224 → cellCheck j=true :=
  runSound cellCheck 18208 16 (by decide +kernel)
private theorem leaf18224 : ∀ j, 18224≤j → j<18240 → cellCheck j=true :=
  runSound cellCheck 18224 16 (by decide +kernel)
private theorem leaf18240 : ∀ j, 18240≤j → j<18256 → cellCheck j=true :=
  runSound cellCheck 18240 16 (by decide +kernel)
private theorem leaf18256 : ∀ j, 18256≤j → j<18272 → cellCheck j=true :=
  runSound cellCheck 18256 16 (by decide +kernel)
private theorem leaf18272 : ∀ j, 18272≤j → j<18288 → cellCheck j=true :=
  runSound cellCheck 18272 16 (by decide +kernel)
private theorem leaf18288 : ∀ j, 18288≤j → j<18304 → cellCheck j=true :=
  runSound cellCheck 18288 16 (by decide +kernel)
private theorem leaf18304 : ∀ j, 18304≤j → j<18320 → cellCheck j=true :=
  runSound cellCheck 18304 16 (by decide +kernel)
private theorem leaf18320 : ∀ j, 18320≤j → j<18336 → cellCheck j=true :=
  runSound cellCheck 18320 16 (by decide +kernel)
private theorem leaf18336 : ∀ j, 18336≤j → j<18352 → cellCheck j=true :=
  runSound cellCheck 18336 16 (by decide +kernel)
private theorem leaf18352 : ∀ j, 18352≤j → j<18368 → cellCheck j=true :=
  runSound cellCheck 18352 16 (by decide +kernel)
private theorem leaf18368 : ∀ j, 18368≤j → j<18384 → cellCheck j=true :=
  runSound cellCheck 18368 16 (by decide +kernel)
private theorem leaf18384 : ∀ j, 18384≤j → j<18400 → cellCheck j=true :=
  runSound cellCheck 18384 16 (by decide +kernel)
private theorem leaf18400 : ∀ j, 18400≤j → j<18416 → cellCheck j=true :=
  runSound cellCheck 18400 16 (by decide +kernel)
private theorem leaf18416 : ∀ j, 18416≤j → j<18432 → cellCheck j=true :=
  runSound cellCheck 18416 16 (by decide +kernel)
private theorem seg16384_16416 : ∀ j, 16384≤j → j<16416 → cellCheck j=true :=
  joinRuns (i:=16384) (a:=16) (b:=16) leaf16384 leaf16400
private theorem seg16416_16448 : ∀ j, 16416≤j → j<16448 → cellCheck j=true :=
  joinRuns (i:=16416) (a:=16) (b:=16) leaf16416 leaf16432
private theorem seg16448_16480 : ∀ j, 16448≤j → j<16480 → cellCheck j=true :=
  joinRuns (i:=16448) (a:=16) (b:=16) leaf16448 leaf16464
private theorem seg16480_16512 : ∀ j, 16480≤j → j<16512 → cellCheck j=true :=
  joinRuns (i:=16480) (a:=16) (b:=16) leaf16480 leaf16496
private theorem seg16512_16544 : ∀ j, 16512≤j → j<16544 → cellCheck j=true :=
  joinRuns (i:=16512) (a:=16) (b:=16) leaf16512 leaf16528
private theorem seg16544_16576 : ∀ j, 16544≤j → j<16576 → cellCheck j=true :=
  joinRuns (i:=16544) (a:=16) (b:=16) leaf16544 leaf16560
private theorem seg16576_16608 : ∀ j, 16576≤j → j<16608 → cellCheck j=true :=
  joinRuns (i:=16576) (a:=16) (b:=16) leaf16576 leaf16592
private theorem seg16608_16640 : ∀ j, 16608≤j → j<16640 → cellCheck j=true :=
  joinRuns (i:=16608) (a:=16) (b:=16) leaf16608 leaf16624
private theorem seg16640_16672 : ∀ j, 16640≤j → j<16672 → cellCheck j=true :=
  joinRuns (i:=16640) (a:=16) (b:=16) leaf16640 leaf16656
private theorem seg16672_16704 : ∀ j, 16672≤j → j<16704 → cellCheck j=true :=
  joinRuns (i:=16672) (a:=16) (b:=16) leaf16672 leaf16688
private theorem seg16704_16736 : ∀ j, 16704≤j → j<16736 → cellCheck j=true :=
  joinRuns (i:=16704) (a:=16) (b:=16) leaf16704 leaf16720
private theorem seg16736_16768 : ∀ j, 16736≤j → j<16768 → cellCheck j=true :=
  joinRuns (i:=16736) (a:=16) (b:=16) leaf16736 leaf16752
private theorem seg16768_16800 : ∀ j, 16768≤j → j<16800 → cellCheck j=true :=
  joinRuns (i:=16768) (a:=16) (b:=16) leaf16768 leaf16784
private theorem seg16800_16832 : ∀ j, 16800≤j → j<16832 → cellCheck j=true :=
  joinRuns (i:=16800) (a:=16) (b:=16) leaf16800 leaf16816
private theorem seg16832_16864 : ∀ j, 16832≤j → j<16864 → cellCheck j=true :=
  joinRuns (i:=16832) (a:=16) (b:=16) leaf16832 leaf16848
private theorem seg16864_16896 : ∀ j, 16864≤j → j<16896 → cellCheck j=true :=
  joinRuns (i:=16864) (a:=16) (b:=16) leaf16864 leaf16880
private theorem seg16896_16928 : ∀ j, 16896≤j → j<16928 → cellCheck j=true :=
  joinRuns (i:=16896) (a:=16) (b:=16) leaf16896 leaf16912
private theorem seg16928_16960 : ∀ j, 16928≤j → j<16960 → cellCheck j=true :=
  joinRuns (i:=16928) (a:=16) (b:=16) leaf16928 leaf16944
private theorem seg16960_16992 : ∀ j, 16960≤j → j<16992 → cellCheck j=true :=
  joinRuns (i:=16960) (a:=16) (b:=16) leaf16960 leaf16976
private theorem seg16992_17024 : ∀ j, 16992≤j → j<17024 → cellCheck j=true :=
  joinRuns (i:=16992) (a:=16) (b:=16) leaf16992 leaf17008
private theorem seg17024_17056 : ∀ j, 17024≤j → j<17056 → cellCheck j=true :=
  joinRuns (i:=17024) (a:=16) (b:=16) leaf17024 leaf17040
private theorem seg17056_17088 : ∀ j, 17056≤j → j<17088 → cellCheck j=true :=
  joinRuns (i:=17056) (a:=16) (b:=16) leaf17056 leaf17072
private theorem seg17088_17120 : ∀ j, 17088≤j → j<17120 → cellCheck j=true :=
  joinRuns (i:=17088) (a:=16) (b:=16) leaf17088 leaf17104
private theorem seg17120_17152 : ∀ j, 17120≤j → j<17152 → cellCheck j=true :=
  joinRuns (i:=17120) (a:=16) (b:=16) leaf17120 leaf17136
private theorem seg17152_17184 : ∀ j, 17152≤j → j<17184 → cellCheck j=true :=
  joinRuns (i:=17152) (a:=16) (b:=16) leaf17152 leaf17168
private theorem seg17184_17216 : ∀ j, 17184≤j → j<17216 → cellCheck j=true :=
  joinRuns (i:=17184) (a:=16) (b:=16) leaf17184 leaf17200
private theorem seg17216_17248 : ∀ j, 17216≤j → j<17248 → cellCheck j=true :=
  joinRuns (i:=17216) (a:=16) (b:=16) leaf17216 leaf17232
private theorem seg17248_17280 : ∀ j, 17248≤j → j<17280 → cellCheck j=true :=
  joinRuns (i:=17248) (a:=16) (b:=16) leaf17248 leaf17264
private theorem seg17280_17312 : ∀ j, 17280≤j → j<17312 → cellCheck j=true :=
  joinRuns (i:=17280) (a:=16) (b:=16) leaf17280 leaf17296
private theorem seg17312_17344 : ∀ j, 17312≤j → j<17344 → cellCheck j=true :=
  joinRuns (i:=17312) (a:=16) (b:=16) leaf17312 leaf17328
private theorem seg17344_17376 : ∀ j, 17344≤j → j<17376 → cellCheck j=true :=
  joinRuns (i:=17344) (a:=16) (b:=16) leaf17344 leaf17360
private theorem seg17376_17408 : ∀ j, 17376≤j → j<17408 → cellCheck j=true :=
  joinRuns (i:=17376) (a:=16) (b:=16) leaf17376 leaf17392
private theorem seg17408_17440 : ∀ j, 17408≤j → j<17440 → cellCheck j=true :=
  joinRuns (i:=17408) (a:=16) (b:=16) leaf17408 leaf17424
private theorem seg17440_17472 : ∀ j, 17440≤j → j<17472 → cellCheck j=true :=
  joinRuns (i:=17440) (a:=16) (b:=16) leaf17440 leaf17456
private theorem seg17472_17504 : ∀ j, 17472≤j → j<17504 → cellCheck j=true :=
  joinRuns (i:=17472) (a:=16) (b:=16) leaf17472 leaf17488
private theorem seg17504_17536 : ∀ j, 17504≤j → j<17536 → cellCheck j=true :=
  joinRuns (i:=17504) (a:=16) (b:=16) leaf17504 leaf17520
private theorem seg17536_17568 : ∀ j, 17536≤j → j<17568 → cellCheck j=true :=
  joinRuns (i:=17536) (a:=16) (b:=16) leaf17536 leaf17552
private theorem seg17568_17600 : ∀ j, 17568≤j → j<17600 → cellCheck j=true :=
  joinRuns (i:=17568) (a:=16) (b:=16) leaf17568 leaf17584
private theorem seg17600_17632 : ∀ j, 17600≤j → j<17632 → cellCheck j=true :=
  joinRuns (i:=17600) (a:=16) (b:=16) leaf17600 leaf17616
private theorem seg17632_17664 : ∀ j, 17632≤j → j<17664 → cellCheck j=true :=
  joinRuns (i:=17632) (a:=16) (b:=16) leaf17632 leaf17648
private theorem seg17664_17696 : ∀ j, 17664≤j → j<17696 → cellCheck j=true :=
  joinRuns (i:=17664) (a:=16) (b:=16) leaf17664 leaf17680
private theorem seg17696_17728 : ∀ j, 17696≤j → j<17728 → cellCheck j=true :=
  joinRuns (i:=17696) (a:=16) (b:=16) leaf17696 leaf17712
private theorem seg17728_17760 : ∀ j, 17728≤j → j<17760 → cellCheck j=true :=
  joinRuns (i:=17728) (a:=16) (b:=16) leaf17728 leaf17744
private theorem seg17760_17792 : ∀ j, 17760≤j → j<17792 → cellCheck j=true :=
  joinRuns (i:=17760) (a:=16) (b:=16) leaf17760 leaf17776
private theorem seg17792_17824 : ∀ j, 17792≤j → j<17824 → cellCheck j=true :=
  joinRuns (i:=17792) (a:=16) (b:=16) leaf17792 leaf17808
private theorem seg17824_17856 : ∀ j, 17824≤j → j<17856 → cellCheck j=true :=
  joinRuns (i:=17824) (a:=16) (b:=16) leaf17824 leaf17840
private theorem seg17856_17888 : ∀ j, 17856≤j → j<17888 → cellCheck j=true :=
  joinRuns (i:=17856) (a:=16) (b:=16) leaf17856 leaf17872
private theorem seg17888_17920 : ∀ j, 17888≤j → j<17920 → cellCheck j=true :=
  joinRuns (i:=17888) (a:=16) (b:=16) leaf17888 leaf17904
private theorem seg17920_17952 : ∀ j, 17920≤j → j<17952 → cellCheck j=true :=
  joinRuns (i:=17920) (a:=16) (b:=16) leaf17920 leaf17936
private theorem seg17952_17984 : ∀ j, 17952≤j → j<17984 → cellCheck j=true :=
  joinRuns (i:=17952) (a:=16) (b:=16) leaf17952 leaf17968
private theorem seg17984_18016 : ∀ j, 17984≤j → j<18016 → cellCheck j=true :=
  joinRuns (i:=17984) (a:=16) (b:=16) leaf17984 leaf18000
private theorem seg18016_18048 : ∀ j, 18016≤j → j<18048 → cellCheck j=true :=
  joinRuns (i:=18016) (a:=16) (b:=16) leaf18016 leaf18032
private theorem seg18048_18080 : ∀ j, 18048≤j → j<18080 → cellCheck j=true :=
  joinRuns (i:=18048) (a:=16) (b:=16) leaf18048 leaf18064
private theorem seg18080_18112 : ∀ j, 18080≤j → j<18112 → cellCheck j=true :=
  joinRuns (i:=18080) (a:=16) (b:=16) leaf18080 leaf18096
private theorem seg18112_18144 : ∀ j, 18112≤j → j<18144 → cellCheck j=true :=
  joinRuns (i:=18112) (a:=16) (b:=16) leaf18112 leaf18128
private theorem seg18144_18176 : ∀ j, 18144≤j → j<18176 → cellCheck j=true :=
  joinRuns (i:=18144) (a:=16) (b:=16) leaf18144 leaf18160
private theorem seg18176_18208 : ∀ j, 18176≤j → j<18208 → cellCheck j=true :=
  joinRuns (i:=18176) (a:=16) (b:=16) leaf18176 leaf18192
private theorem seg18208_18240 : ∀ j, 18208≤j → j<18240 → cellCheck j=true :=
  joinRuns (i:=18208) (a:=16) (b:=16) leaf18208 leaf18224
private theorem seg18240_18272 : ∀ j, 18240≤j → j<18272 → cellCheck j=true :=
  joinRuns (i:=18240) (a:=16) (b:=16) leaf18240 leaf18256
private theorem seg18272_18304 : ∀ j, 18272≤j → j<18304 → cellCheck j=true :=
  joinRuns (i:=18272) (a:=16) (b:=16) leaf18272 leaf18288
private theorem seg18304_18336 : ∀ j, 18304≤j → j<18336 → cellCheck j=true :=
  joinRuns (i:=18304) (a:=16) (b:=16) leaf18304 leaf18320
private theorem seg18336_18368 : ∀ j, 18336≤j → j<18368 → cellCheck j=true :=
  joinRuns (i:=18336) (a:=16) (b:=16) leaf18336 leaf18352
private theorem seg18368_18400 : ∀ j, 18368≤j → j<18400 → cellCheck j=true :=
  joinRuns (i:=18368) (a:=16) (b:=16) leaf18368 leaf18384
private theorem seg18400_18432 : ∀ j, 18400≤j → j<18432 → cellCheck j=true :=
  joinRuns (i:=18400) (a:=16) (b:=16) leaf18400 leaf18416
private theorem seg16384_16448 : ∀ j, 16384≤j → j<16448 → cellCheck j=true :=
  joinRuns (i:=16384) (a:=32) (b:=32) seg16384_16416 seg16416_16448
private theorem seg16448_16512 : ∀ j, 16448≤j → j<16512 → cellCheck j=true :=
  joinRuns (i:=16448) (a:=32) (b:=32) seg16448_16480 seg16480_16512
private theorem seg16512_16576 : ∀ j, 16512≤j → j<16576 → cellCheck j=true :=
  joinRuns (i:=16512) (a:=32) (b:=32) seg16512_16544 seg16544_16576
private theorem seg16576_16640 : ∀ j, 16576≤j → j<16640 → cellCheck j=true :=
  joinRuns (i:=16576) (a:=32) (b:=32) seg16576_16608 seg16608_16640
private theorem seg16640_16704 : ∀ j, 16640≤j → j<16704 → cellCheck j=true :=
  joinRuns (i:=16640) (a:=32) (b:=32) seg16640_16672 seg16672_16704
private theorem seg16704_16768 : ∀ j, 16704≤j → j<16768 → cellCheck j=true :=
  joinRuns (i:=16704) (a:=32) (b:=32) seg16704_16736 seg16736_16768
private theorem seg16768_16832 : ∀ j, 16768≤j → j<16832 → cellCheck j=true :=
  joinRuns (i:=16768) (a:=32) (b:=32) seg16768_16800 seg16800_16832
private theorem seg16832_16896 : ∀ j, 16832≤j → j<16896 → cellCheck j=true :=
  joinRuns (i:=16832) (a:=32) (b:=32) seg16832_16864 seg16864_16896
private theorem seg16896_16960 : ∀ j, 16896≤j → j<16960 → cellCheck j=true :=
  joinRuns (i:=16896) (a:=32) (b:=32) seg16896_16928 seg16928_16960
private theorem seg16960_17024 : ∀ j, 16960≤j → j<17024 → cellCheck j=true :=
  joinRuns (i:=16960) (a:=32) (b:=32) seg16960_16992 seg16992_17024
private theorem seg17024_17088 : ∀ j, 17024≤j → j<17088 → cellCheck j=true :=
  joinRuns (i:=17024) (a:=32) (b:=32) seg17024_17056 seg17056_17088
private theorem seg17088_17152 : ∀ j, 17088≤j → j<17152 → cellCheck j=true :=
  joinRuns (i:=17088) (a:=32) (b:=32) seg17088_17120 seg17120_17152
private theorem seg17152_17216 : ∀ j, 17152≤j → j<17216 → cellCheck j=true :=
  joinRuns (i:=17152) (a:=32) (b:=32) seg17152_17184 seg17184_17216
private theorem seg17216_17280 : ∀ j, 17216≤j → j<17280 → cellCheck j=true :=
  joinRuns (i:=17216) (a:=32) (b:=32) seg17216_17248 seg17248_17280
private theorem seg17280_17344 : ∀ j, 17280≤j → j<17344 → cellCheck j=true :=
  joinRuns (i:=17280) (a:=32) (b:=32) seg17280_17312 seg17312_17344
private theorem seg17344_17408 : ∀ j, 17344≤j → j<17408 → cellCheck j=true :=
  joinRuns (i:=17344) (a:=32) (b:=32) seg17344_17376 seg17376_17408
private theorem seg17408_17472 : ∀ j, 17408≤j → j<17472 → cellCheck j=true :=
  joinRuns (i:=17408) (a:=32) (b:=32) seg17408_17440 seg17440_17472
private theorem seg17472_17536 : ∀ j, 17472≤j → j<17536 → cellCheck j=true :=
  joinRuns (i:=17472) (a:=32) (b:=32) seg17472_17504 seg17504_17536
private theorem seg17536_17600 : ∀ j, 17536≤j → j<17600 → cellCheck j=true :=
  joinRuns (i:=17536) (a:=32) (b:=32) seg17536_17568 seg17568_17600
private theorem seg17600_17664 : ∀ j, 17600≤j → j<17664 → cellCheck j=true :=
  joinRuns (i:=17600) (a:=32) (b:=32) seg17600_17632 seg17632_17664
private theorem seg17664_17728 : ∀ j, 17664≤j → j<17728 → cellCheck j=true :=
  joinRuns (i:=17664) (a:=32) (b:=32) seg17664_17696 seg17696_17728
private theorem seg17728_17792 : ∀ j, 17728≤j → j<17792 → cellCheck j=true :=
  joinRuns (i:=17728) (a:=32) (b:=32) seg17728_17760 seg17760_17792
private theorem seg17792_17856 : ∀ j, 17792≤j → j<17856 → cellCheck j=true :=
  joinRuns (i:=17792) (a:=32) (b:=32) seg17792_17824 seg17824_17856
private theorem seg17856_17920 : ∀ j, 17856≤j → j<17920 → cellCheck j=true :=
  joinRuns (i:=17856) (a:=32) (b:=32) seg17856_17888 seg17888_17920
private theorem seg17920_17984 : ∀ j, 17920≤j → j<17984 → cellCheck j=true :=
  joinRuns (i:=17920) (a:=32) (b:=32) seg17920_17952 seg17952_17984
private theorem seg17984_18048 : ∀ j, 17984≤j → j<18048 → cellCheck j=true :=
  joinRuns (i:=17984) (a:=32) (b:=32) seg17984_18016 seg18016_18048
private theorem seg18048_18112 : ∀ j, 18048≤j → j<18112 → cellCheck j=true :=
  joinRuns (i:=18048) (a:=32) (b:=32) seg18048_18080 seg18080_18112
private theorem seg18112_18176 : ∀ j, 18112≤j → j<18176 → cellCheck j=true :=
  joinRuns (i:=18112) (a:=32) (b:=32) seg18112_18144 seg18144_18176
private theorem seg18176_18240 : ∀ j, 18176≤j → j<18240 → cellCheck j=true :=
  joinRuns (i:=18176) (a:=32) (b:=32) seg18176_18208 seg18208_18240
private theorem seg18240_18304 : ∀ j, 18240≤j → j<18304 → cellCheck j=true :=
  joinRuns (i:=18240) (a:=32) (b:=32) seg18240_18272 seg18272_18304
private theorem seg18304_18368 : ∀ j, 18304≤j → j<18368 → cellCheck j=true :=
  joinRuns (i:=18304) (a:=32) (b:=32) seg18304_18336 seg18336_18368
private theorem seg18368_18432 : ∀ j, 18368≤j → j<18432 → cellCheck j=true :=
  joinRuns (i:=18368) (a:=32) (b:=32) seg18368_18400 seg18400_18432
private theorem seg16384_16512 : ∀ j, 16384≤j → j<16512 → cellCheck j=true :=
  joinRuns (i:=16384) (a:=64) (b:=64) seg16384_16448 seg16448_16512
private theorem seg16512_16640 : ∀ j, 16512≤j → j<16640 → cellCheck j=true :=
  joinRuns (i:=16512) (a:=64) (b:=64) seg16512_16576 seg16576_16640
private theorem seg16640_16768 : ∀ j, 16640≤j → j<16768 → cellCheck j=true :=
  joinRuns (i:=16640) (a:=64) (b:=64) seg16640_16704 seg16704_16768
private theorem seg16768_16896 : ∀ j, 16768≤j → j<16896 → cellCheck j=true :=
  joinRuns (i:=16768) (a:=64) (b:=64) seg16768_16832 seg16832_16896
private theorem seg16896_17024 : ∀ j, 16896≤j → j<17024 → cellCheck j=true :=
  joinRuns (i:=16896) (a:=64) (b:=64) seg16896_16960 seg16960_17024
private theorem seg17024_17152 : ∀ j, 17024≤j → j<17152 → cellCheck j=true :=
  joinRuns (i:=17024) (a:=64) (b:=64) seg17024_17088 seg17088_17152
private theorem seg17152_17280 : ∀ j, 17152≤j → j<17280 → cellCheck j=true :=
  joinRuns (i:=17152) (a:=64) (b:=64) seg17152_17216 seg17216_17280
private theorem seg17280_17408 : ∀ j, 17280≤j → j<17408 → cellCheck j=true :=
  joinRuns (i:=17280) (a:=64) (b:=64) seg17280_17344 seg17344_17408
private theorem seg17408_17536 : ∀ j, 17408≤j → j<17536 → cellCheck j=true :=
  joinRuns (i:=17408) (a:=64) (b:=64) seg17408_17472 seg17472_17536
private theorem seg17536_17664 : ∀ j, 17536≤j → j<17664 → cellCheck j=true :=
  joinRuns (i:=17536) (a:=64) (b:=64) seg17536_17600 seg17600_17664
private theorem seg17664_17792 : ∀ j, 17664≤j → j<17792 → cellCheck j=true :=
  joinRuns (i:=17664) (a:=64) (b:=64) seg17664_17728 seg17728_17792
private theorem seg17792_17920 : ∀ j, 17792≤j → j<17920 → cellCheck j=true :=
  joinRuns (i:=17792) (a:=64) (b:=64) seg17792_17856 seg17856_17920
private theorem seg17920_18048 : ∀ j, 17920≤j → j<18048 → cellCheck j=true :=
  joinRuns (i:=17920) (a:=64) (b:=64) seg17920_17984 seg17984_18048
private theorem seg18048_18176 : ∀ j, 18048≤j → j<18176 → cellCheck j=true :=
  joinRuns (i:=18048) (a:=64) (b:=64) seg18048_18112 seg18112_18176
private theorem seg18176_18304 : ∀ j, 18176≤j → j<18304 → cellCheck j=true :=
  joinRuns (i:=18176) (a:=64) (b:=64) seg18176_18240 seg18240_18304
private theorem seg18304_18432 : ∀ j, 18304≤j → j<18432 → cellCheck j=true :=
  joinRuns (i:=18304) (a:=64) (b:=64) seg18304_18368 seg18368_18432
private theorem seg16384_16640 : ∀ j, 16384≤j → j<16640 → cellCheck j=true :=
  joinRuns (i:=16384) (a:=128) (b:=128) seg16384_16512 seg16512_16640
private theorem seg16640_16896 : ∀ j, 16640≤j → j<16896 → cellCheck j=true :=
  joinRuns (i:=16640) (a:=128) (b:=128) seg16640_16768 seg16768_16896
private theorem seg16896_17152 : ∀ j, 16896≤j → j<17152 → cellCheck j=true :=
  joinRuns (i:=16896) (a:=128) (b:=128) seg16896_17024 seg17024_17152
private theorem seg17152_17408 : ∀ j, 17152≤j → j<17408 → cellCheck j=true :=
  joinRuns (i:=17152) (a:=128) (b:=128) seg17152_17280 seg17280_17408
private theorem seg17408_17664 : ∀ j, 17408≤j → j<17664 → cellCheck j=true :=
  joinRuns (i:=17408) (a:=128) (b:=128) seg17408_17536 seg17536_17664
private theorem seg17664_17920 : ∀ j, 17664≤j → j<17920 → cellCheck j=true :=
  joinRuns (i:=17664) (a:=128) (b:=128) seg17664_17792 seg17792_17920
private theorem seg17920_18176 : ∀ j, 17920≤j → j<18176 → cellCheck j=true :=
  joinRuns (i:=17920) (a:=128) (b:=128) seg17920_18048 seg18048_18176
private theorem seg18176_18432 : ∀ j, 18176≤j → j<18432 → cellCheck j=true :=
  joinRuns (i:=18176) (a:=128) (b:=128) seg18176_18304 seg18304_18432
private theorem seg16384_16896 : ∀ j, 16384≤j → j<16896 → cellCheck j=true :=
  joinRuns (i:=16384) (a:=256) (b:=256) seg16384_16640 seg16640_16896
private theorem seg16896_17408 : ∀ j, 16896≤j → j<17408 → cellCheck j=true :=
  joinRuns (i:=16896) (a:=256) (b:=256) seg16896_17152 seg17152_17408
private theorem seg17408_17920 : ∀ j, 17408≤j → j<17920 → cellCheck j=true :=
  joinRuns (i:=17408) (a:=256) (b:=256) seg17408_17664 seg17664_17920
private theorem seg17920_18432 : ∀ j, 17920≤j → j<18432 → cellCheck j=true :=
  joinRuns (i:=17920) (a:=256) (b:=256) seg17920_18176 seg18176_18432
private theorem seg16384_17408 : ∀ j, 16384≤j → j<17408 → cellCheck j=true :=
  joinRuns (i:=16384) (a:=512) (b:=512) seg16384_16896 seg16896_17408
private theorem seg17408_18432 : ∀ j, 17408≤j → j<18432 → cellCheck j=true :=
  joinRuns (i:=17408) (a:=512) (b:=512) seg17408_17920 seg17920_18432
private theorem seg16384_18432 : ∀ j, 16384≤j → j<18432 → cellCheck j=true :=
  joinRuns (i:=16384) (a:=1024) (b:=1024) seg16384_17408 seg17408_18432
theorem cellStripe16384 : ∀ j, 16384≤j → j<18432 → cellCheck j=true := seg16384_18432
end SplineGap.Dual.Witness
