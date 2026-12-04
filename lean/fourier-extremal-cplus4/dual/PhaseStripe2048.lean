import PhaseCoordinates
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SplineGap.Dual.Witness
private theorem leaf2048 : ∀ j, 2048≤j → j<2080 → phaseCheck j=true :=
  runSound phaseCheck 2048 32 (by decide +kernel)
private theorem leaf2080 : ∀ j, 2080≤j → j<2112 → phaseCheck j=true :=
  runSound phaseCheck 2080 32 (by decide +kernel)
private theorem leaf2112 : ∀ j, 2112≤j → j<2144 → phaseCheck j=true :=
  runSound phaseCheck 2112 32 (by decide +kernel)
private theorem leaf2144 : ∀ j, 2144≤j → j<2176 → phaseCheck j=true :=
  runSound phaseCheck 2144 32 (by decide +kernel)
private theorem leaf2176 : ∀ j, 2176≤j → j<2208 → phaseCheck j=true :=
  runSound phaseCheck 2176 32 (by decide +kernel)
private theorem leaf2208 : ∀ j, 2208≤j → j<2240 → phaseCheck j=true :=
  runSound phaseCheck 2208 32 (by decide +kernel)
private theorem leaf2240 : ∀ j, 2240≤j → j<2272 → phaseCheck j=true :=
  runSound phaseCheck 2240 32 (by decide +kernel)
private theorem leaf2272 : ∀ j, 2272≤j → j<2304 → phaseCheck j=true :=
  runSound phaseCheck 2272 32 (by decide +kernel)
private theorem leaf2304 : ∀ j, 2304≤j → j<2336 → phaseCheck j=true :=
  runSound phaseCheck 2304 32 (by decide +kernel)
private theorem leaf2336 : ∀ j, 2336≤j → j<2368 → phaseCheck j=true :=
  runSound phaseCheck 2336 32 (by decide +kernel)
private theorem leaf2368 : ∀ j, 2368≤j → j<2400 → phaseCheck j=true :=
  runSound phaseCheck 2368 32 (by decide +kernel)
private theorem leaf2400 : ∀ j, 2400≤j → j<2432 → phaseCheck j=true :=
  runSound phaseCheck 2400 32 (by decide +kernel)
private theorem leaf2432 : ∀ j, 2432≤j → j<2464 → phaseCheck j=true :=
  runSound phaseCheck 2432 32 (by decide +kernel)
private theorem leaf2464 : ∀ j, 2464≤j → j<2496 → phaseCheck j=true :=
  runSound phaseCheck 2464 32 (by decide +kernel)
private theorem leaf2496 : ∀ j, 2496≤j → j<2528 → phaseCheck j=true :=
  runSound phaseCheck 2496 32 (by decide +kernel)
private theorem leaf2528 : ∀ j, 2528≤j → j<2560 → phaseCheck j=true :=
  runSound phaseCheck 2528 32 (by decide +kernel)
private theorem leaf2560 : ∀ j, 2560≤j → j<2592 → phaseCheck j=true :=
  runSound phaseCheck 2560 32 (by decide +kernel)
private theorem leaf2592 : ∀ j, 2592≤j → j<2624 → phaseCheck j=true :=
  runSound phaseCheck 2592 32 (by decide +kernel)
private theorem leaf2624 : ∀ j, 2624≤j → j<2656 → phaseCheck j=true :=
  runSound phaseCheck 2624 32 (by decide +kernel)
private theorem leaf2656 : ∀ j, 2656≤j → j<2688 → phaseCheck j=true :=
  runSound phaseCheck 2656 32 (by decide +kernel)
private theorem leaf2688 : ∀ j, 2688≤j → j<2720 → phaseCheck j=true :=
  runSound phaseCheck 2688 32 (by decide +kernel)
private theorem leaf2720 : ∀ j, 2720≤j → j<2752 → phaseCheck j=true :=
  runSound phaseCheck 2720 32 (by decide +kernel)
private theorem leaf2752 : ∀ j, 2752≤j → j<2784 → phaseCheck j=true :=
  runSound phaseCheck 2752 32 (by decide +kernel)
private theorem leaf2784 : ∀ j, 2784≤j → j<2816 → phaseCheck j=true :=
  runSound phaseCheck 2784 32 (by decide +kernel)
private theorem leaf2816 : ∀ j, 2816≤j → j<2848 → phaseCheck j=true :=
  runSound phaseCheck 2816 32 (by decide +kernel)
private theorem leaf2848 : ∀ j, 2848≤j → j<2880 → phaseCheck j=true :=
  runSound phaseCheck 2848 32 (by decide +kernel)
private theorem leaf2880 : ∀ j, 2880≤j → j<2912 → phaseCheck j=true :=
  runSound phaseCheck 2880 32 (by decide +kernel)
private theorem leaf2912 : ∀ j, 2912≤j → j<2944 → phaseCheck j=true :=
  runSound phaseCheck 2912 32 (by decide +kernel)
private theorem leaf2944 : ∀ j, 2944≤j → j<2976 → phaseCheck j=true :=
  runSound phaseCheck 2944 32 (by decide +kernel)
private theorem leaf2976 : ∀ j, 2976≤j → j<3008 → phaseCheck j=true :=
  runSound phaseCheck 2976 32 (by decide +kernel)
private theorem leaf3008 : ∀ j, 3008≤j → j<3040 → phaseCheck j=true :=
  runSound phaseCheck 3008 32 (by decide +kernel)
private theorem leaf3040 : ∀ j, 3040≤j → j<3072 → phaseCheck j=true :=
  runSound phaseCheck 3040 32 (by decide +kernel)
private theorem leaf3072 : ∀ j, 3072≤j → j<3104 → phaseCheck j=true :=
  runSound phaseCheck 3072 32 (by decide +kernel)
private theorem leaf3104 : ∀ j, 3104≤j → j<3136 → phaseCheck j=true :=
  runSound phaseCheck 3104 32 (by decide +kernel)
private theorem leaf3136 : ∀ j, 3136≤j → j<3168 → phaseCheck j=true :=
  runSound phaseCheck 3136 32 (by decide +kernel)
private theorem leaf3168 : ∀ j, 3168≤j → j<3200 → phaseCheck j=true :=
  runSound phaseCheck 3168 32 (by decide +kernel)
private theorem leaf3200 : ∀ j, 3200≤j → j<3232 → phaseCheck j=true :=
  runSound phaseCheck 3200 32 (by decide +kernel)
private theorem leaf3232 : ∀ j, 3232≤j → j<3264 → phaseCheck j=true :=
  runSound phaseCheck 3232 32 (by decide +kernel)
private theorem leaf3264 : ∀ j, 3264≤j → j<3296 → phaseCheck j=true :=
  runSound phaseCheck 3264 32 (by decide +kernel)
private theorem leaf3296 : ∀ j, 3296≤j → j<3328 → phaseCheck j=true :=
  runSound phaseCheck 3296 32 (by decide +kernel)
private theorem leaf3328 : ∀ j, 3328≤j → j<3360 → phaseCheck j=true :=
  runSound phaseCheck 3328 32 (by decide +kernel)
private theorem leaf3360 : ∀ j, 3360≤j → j<3392 → phaseCheck j=true :=
  runSound phaseCheck 3360 32 (by decide +kernel)
private theorem leaf3392 : ∀ j, 3392≤j → j<3424 → phaseCheck j=true :=
  runSound phaseCheck 3392 32 (by decide +kernel)
private theorem leaf3424 : ∀ j, 3424≤j → j<3456 → phaseCheck j=true :=
  runSound phaseCheck 3424 32 (by decide +kernel)
private theorem leaf3456 : ∀ j, 3456≤j → j<3488 → phaseCheck j=true :=
  runSound phaseCheck 3456 32 (by decide +kernel)
private theorem leaf3488 : ∀ j, 3488≤j → j<3520 → phaseCheck j=true :=
  runSound phaseCheck 3488 32 (by decide +kernel)
private theorem leaf3520 : ∀ j, 3520≤j → j<3552 → phaseCheck j=true :=
  runSound phaseCheck 3520 32 (by decide +kernel)
private theorem leaf3552 : ∀ j, 3552≤j → j<3584 → phaseCheck j=true :=
  runSound phaseCheck 3552 32 (by decide +kernel)
private theorem leaf3584 : ∀ j, 3584≤j → j<3616 → phaseCheck j=true :=
  runSound phaseCheck 3584 32 (by decide +kernel)
private theorem leaf3616 : ∀ j, 3616≤j → j<3648 → phaseCheck j=true :=
  runSound phaseCheck 3616 32 (by decide +kernel)
private theorem leaf3648 : ∀ j, 3648≤j → j<3680 → phaseCheck j=true :=
  runSound phaseCheck 3648 32 (by decide +kernel)
private theorem leaf3680 : ∀ j, 3680≤j → j<3712 → phaseCheck j=true :=
  runSound phaseCheck 3680 32 (by decide +kernel)
private theorem leaf3712 : ∀ j, 3712≤j → j<3744 → phaseCheck j=true :=
  runSound phaseCheck 3712 32 (by decide +kernel)
private theorem leaf3744 : ∀ j, 3744≤j → j<3776 → phaseCheck j=true :=
  runSound phaseCheck 3744 32 (by decide +kernel)
private theorem leaf3776 : ∀ j, 3776≤j → j<3808 → phaseCheck j=true :=
  runSound phaseCheck 3776 32 (by decide +kernel)
private theorem leaf3808 : ∀ j, 3808≤j → j<3840 → phaseCheck j=true :=
  runSound phaseCheck 3808 32 (by decide +kernel)
private theorem leaf3840 : ∀ j, 3840≤j → j<3872 → phaseCheck j=true :=
  runSound phaseCheck 3840 32 (by decide +kernel)
private theorem leaf3872 : ∀ j, 3872≤j → j<3904 → phaseCheck j=true :=
  runSound phaseCheck 3872 32 (by decide +kernel)
private theorem leaf3904 : ∀ j, 3904≤j → j<3936 → phaseCheck j=true :=
  runSound phaseCheck 3904 32 (by decide +kernel)
private theorem leaf3936 : ∀ j, 3936≤j → j<3968 → phaseCheck j=true :=
  runSound phaseCheck 3936 32 (by decide +kernel)
private theorem leaf3968 : ∀ j, 3968≤j → j<4000 → phaseCheck j=true :=
  runSound phaseCheck 3968 32 (by decide +kernel)
private theorem leaf4000 : ∀ j, 4000≤j → j<4032 → phaseCheck j=true :=
  runSound phaseCheck 4000 32 (by decide +kernel)
private theorem leaf4032 : ∀ j, 4032≤j → j<4064 → phaseCheck j=true :=
  runSound phaseCheck 4032 32 (by decide +kernel)
private theorem leaf4064 : ∀ j, 4064≤j → j<4096 → phaseCheck j=true :=
  runSound phaseCheck 4064 32 (by decide +kernel)
private theorem seg2048_2112 : ∀ j, 2048≤j → j<2112 → phaseCheck j=true :=
  joinRuns (i:=2048) (a:=32) (b:=32) leaf2048 leaf2080
private theorem seg2112_2176 : ∀ j, 2112≤j → j<2176 → phaseCheck j=true :=
  joinRuns (i:=2112) (a:=32) (b:=32) leaf2112 leaf2144
private theorem seg2176_2240 : ∀ j, 2176≤j → j<2240 → phaseCheck j=true :=
  joinRuns (i:=2176) (a:=32) (b:=32) leaf2176 leaf2208
private theorem seg2240_2304 : ∀ j, 2240≤j → j<2304 → phaseCheck j=true :=
  joinRuns (i:=2240) (a:=32) (b:=32) leaf2240 leaf2272
private theorem seg2304_2368 : ∀ j, 2304≤j → j<2368 → phaseCheck j=true :=
  joinRuns (i:=2304) (a:=32) (b:=32) leaf2304 leaf2336
private theorem seg2368_2432 : ∀ j, 2368≤j → j<2432 → phaseCheck j=true :=
  joinRuns (i:=2368) (a:=32) (b:=32) leaf2368 leaf2400
private theorem seg2432_2496 : ∀ j, 2432≤j → j<2496 → phaseCheck j=true :=
  joinRuns (i:=2432) (a:=32) (b:=32) leaf2432 leaf2464
private theorem seg2496_2560 : ∀ j, 2496≤j → j<2560 → phaseCheck j=true :=
  joinRuns (i:=2496) (a:=32) (b:=32) leaf2496 leaf2528
private theorem seg2560_2624 : ∀ j, 2560≤j → j<2624 → phaseCheck j=true :=
  joinRuns (i:=2560) (a:=32) (b:=32) leaf2560 leaf2592
private theorem seg2624_2688 : ∀ j, 2624≤j → j<2688 → phaseCheck j=true :=
  joinRuns (i:=2624) (a:=32) (b:=32) leaf2624 leaf2656
private theorem seg2688_2752 : ∀ j, 2688≤j → j<2752 → phaseCheck j=true :=
  joinRuns (i:=2688) (a:=32) (b:=32) leaf2688 leaf2720
private theorem seg2752_2816 : ∀ j, 2752≤j → j<2816 → phaseCheck j=true :=
  joinRuns (i:=2752) (a:=32) (b:=32) leaf2752 leaf2784
private theorem seg2816_2880 : ∀ j, 2816≤j → j<2880 → phaseCheck j=true :=
  joinRuns (i:=2816) (a:=32) (b:=32) leaf2816 leaf2848
private theorem seg2880_2944 : ∀ j, 2880≤j → j<2944 → phaseCheck j=true :=
  joinRuns (i:=2880) (a:=32) (b:=32) leaf2880 leaf2912
private theorem seg2944_3008 : ∀ j, 2944≤j → j<3008 → phaseCheck j=true :=
  joinRuns (i:=2944) (a:=32) (b:=32) leaf2944 leaf2976
private theorem seg3008_3072 : ∀ j, 3008≤j → j<3072 → phaseCheck j=true :=
  joinRuns (i:=3008) (a:=32) (b:=32) leaf3008 leaf3040
private theorem seg3072_3136 : ∀ j, 3072≤j → j<3136 → phaseCheck j=true :=
  joinRuns (i:=3072) (a:=32) (b:=32) leaf3072 leaf3104
private theorem seg3136_3200 : ∀ j, 3136≤j → j<3200 → phaseCheck j=true :=
  joinRuns (i:=3136) (a:=32) (b:=32) leaf3136 leaf3168
private theorem seg3200_3264 : ∀ j, 3200≤j → j<3264 → phaseCheck j=true :=
  joinRuns (i:=3200) (a:=32) (b:=32) leaf3200 leaf3232
private theorem seg3264_3328 : ∀ j, 3264≤j → j<3328 → phaseCheck j=true :=
  joinRuns (i:=3264) (a:=32) (b:=32) leaf3264 leaf3296
private theorem seg3328_3392 : ∀ j, 3328≤j → j<3392 → phaseCheck j=true :=
  joinRuns (i:=3328) (a:=32) (b:=32) leaf3328 leaf3360
private theorem seg3392_3456 : ∀ j, 3392≤j → j<3456 → phaseCheck j=true :=
  joinRuns (i:=3392) (a:=32) (b:=32) leaf3392 leaf3424
private theorem seg3456_3520 : ∀ j, 3456≤j → j<3520 → phaseCheck j=true :=
  joinRuns (i:=3456) (a:=32) (b:=32) leaf3456 leaf3488
private theorem seg3520_3584 : ∀ j, 3520≤j → j<3584 → phaseCheck j=true :=
  joinRuns (i:=3520) (a:=32) (b:=32) leaf3520 leaf3552
private theorem seg3584_3648 : ∀ j, 3584≤j → j<3648 → phaseCheck j=true :=
  joinRuns (i:=3584) (a:=32) (b:=32) leaf3584 leaf3616
private theorem seg3648_3712 : ∀ j, 3648≤j → j<3712 → phaseCheck j=true :=
  joinRuns (i:=3648) (a:=32) (b:=32) leaf3648 leaf3680
private theorem seg3712_3776 : ∀ j, 3712≤j → j<3776 → phaseCheck j=true :=
  joinRuns (i:=3712) (a:=32) (b:=32) leaf3712 leaf3744
private theorem seg3776_3840 : ∀ j, 3776≤j → j<3840 → phaseCheck j=true :=
  joinRuns (i:=3776) (a:=32) (b:=32) leaf3776 leaf3808
private theorem seg3840_3904 : ∀ j, 3840≤j → j<3904 → phaseCheck j=true :=
  joinRuns (i:=3840) (a:=32) (b:=32) leaf3840 leaf3872
private theorem seg3904_3968 : ∀ j, 3904≤j → j<3968 → phaseCheck j=true :=
  joinRuns (i:=3904) (a:=32) (b:=32) leaf3904 leaf3936
private theorem seg3968_4032 : ∀ j, 3968≤j → j<4032 → phaseCheck j=true :=
  joinRuns (i:=3968) (a:=32) (b:=32) leaf3968 leaf4000
private theorem seg4032_4096 : ∀ j, 4032≤j → j<4096 → phaseCheck j=true :=
  joinRuns (i:=4032) (a:=32) (b:=32) leaf4032 leaf4064
private theorem seg2048_2176 : ∀ j, 2048≤j → j<2176 → phaseCheck j=true :=
  joinRuns (i:=2048) (a:=64) (b:=64) seg2048_2112 seg2112_2176
private theorem seg2176_2304 : ∀ j, 2176≤j → j<2304 → phaseCheck j=true :=
  joinRuns (i:=2176) (a:=64) (b:=64) seg2176_2240 seg2240_2304
private theorem seg2304_2432 : ∀ j, 2304≤j → j<2432 → phaseCheck j=true :=
  joinRuns (i:=2304) (a:=64) (b:=64) seg2304_2368 seg2368_2432
private theorem seg2432_2560 : ∀ j, 2432≤j → j<2560 → phaseCheck j=true :=
  joinRuns (i:=2432) (a:=64) (b:=64) seg2432_2496 seg2496_2560
private theorem seg2560_2688 : ∀ j, 2560≤j → j<2688 → phaseCheck j=true :=
  joinRuns (i:=2560) (a:=64) (b:=64) seg2560_2624 seg2624_2688
private theorem seg2688_2816 : ∀ j, 2688≤j → j<2816 → phaseCheck j=true :=
  joinRuns (i:=2688) (a:=64) (b:=64) seg2688_2752 seg2752_2816
private theorem seg2816_2944 : ∀ j, 2816≤j → j<2944 → phaseCheck j=true :=
  joinRuns (i:=2816) (a:=64) (b:=64) seg2816_2880 seg2880_2944
private theorem seg2944_3072 : ∀ j, 2944≤j → j<3072 → phaseCheck j=true :=
  joinRuns (i:=2944) (a:=64) (b:=64) seg2944_3008 seg3008_3072
private theorem seg3072_3200 : ∀ j, 3072≤j → j<3200 → phaseCheck j=true :=
  joinRuns (i:=3072) (a:=64) (b:=64) seg3072_3136 seg3136_3200
private theorem seg3200_3328 : ∀ j, 3200≤j → j<3328 → phaseCheck j=true :=
  joinRuns (i:=3200) (a:=64) (b:=64) seg3200_3264 seg3264_3328
private theorem seg3328_3456 : ∀ j, 3328≤j → j<3456 → phaseCheck j=true :=
  joinRuns (i:=3328) (a:=64) (b:=64) seg3328_3392 seg3392_3456
private theorem seg3456_3584 : ∀ j, 3456≤j → j<3584 → phaseCheck j=true :=
  joinRuns (i:=3456) (a:=64) (b:=64) seg3456_3520 seg3520_3584
private theorem seg3584_3712 : ∀ j, 3584≤j → j<3712 → phaseCheck j=true :=
  joinRuns (i:=3584) (a:=64) (b:=64) seg3584_3648 seg3648_3712
private theorem seg3712_3840 : ∀ j, 3712≤j → j<3840 → phaseCheck j=true :=
  joinRuns (i:=3712) (a:=64) (b:=64) seg3712_3776 seg3776_3840
private theorem seg3840_3968 : ∀ j, 3840≤j → j<3968 → phaseCheck j=true :=
  joinRuns (i:=3840) (a:=64) (b:=64) seg3840_3904 seg3904_3968
private theorem seg3968_4096 : ∀ j, 3968≤j → j<4096 → phaseCheck j=true :=
  joinRuns (i:=3968) (a:=64) (b:=64) seg3968_4032 seg4032_4096
private theorem seg2048_2304 : ∀ j, 2048≤j → j<2304 → phaseCheck j=true :=
  joinRuns (i:=2048) (a:=128) (b:=128) seg2048_2176 seg2176_2304
private theorem seg2304_2560 : ∀ j, 2304≤j → j<2560 → phaseCheck j=true :=
  joinRuns (i:=2304) (a:=128) (b:=128) seg2304_2432 seg2432_2560
private theorem seg2560_2816 : ∀ j, 2560≤j → j<2816 → phaseCheck j=true :=
  joinRuns (i:=2560) (a:=128) (b:=128) seg2560_2688 seg2688_2816
private theorem seg2816_3072 : ∀ j, 2816≤j → j<3072 → phaseCheck j=true :=
  joinRuns (i:=2816) (a:=128) (b:=128) seg2816_2944 seg2944_3072
private theorem seg3072_3328 : ∀ j, 3072≤j → j<3328 → phaseCheck j=true :=
  joinRuns (i:=3072) (a:=128) (b:=128) seg3072_3200 seg3200_3328
private theorem seg3328_3584 : ∀ j, 3328≤j → j<3584 → phaseCheck j=true :=
  joinRuns (i:=3328) (a:=128) (b:=128) seg3328_3456 seg3456_3584
private theorem seg3584_3840 : ∀ j, 3584≤j → j<3840 → phaseCheck j=true :=
  joinRuns (i:=3584) (a:=128) (b:=128) seg3584_3712 seg3712_3840
private theorem seg3840_4096 : ∀ j, 3840≤j → j<4096 → phaseCheck j=true :=
  joinRuns (i:=3840) (a:=128) (b:=128) seg3840_3968 seg3968_4096
private theorem seg2048_2560 : ∀ j, 2048≤j → j<2560 → phaseCheck j=true :=
  joinRuns (i:=2048) (a:=256) (b:=256) seg2048_2304 seg2304_2560
private theorem seg2560_3072 : ∀ j, 2560≤j → j<3072 → phaseCheck j=true :=
  joinRuns (i:=2560) (a:=256) (b:=256) seg2560_2816 seg2816_3072
private theorem seg3072_3584 : ∀ j, 3072≤j → j<3584 → phaseCheck j=true :=
  joinRuns (i:=3072) (a:=256) (b:=256) seg3072_3328 seg3328_3584
private theorem seg3584_4096 : ∀ j, 3584≤j → j<4096 → phaseCheck j=true :=
  joinRuns (i:=3584) (a:=256) (b:=256) seg3584_3840 seg3840_4096
private theorem seg2048_3072 : ∀ j, 2048≤j → j<3072 → phaseCheck j=true :=
  joinRuns (i:=2048) (a:=512) (b:=512) seg2048_2560 seg2560_3072
private theorem seg3072_4096 : ∀ j, 3072≤j → j<4096 → phaseCheck j=true :=
  joinRuns (i:=3072) (a:=512) (b:=512) seg3072_3584 seg3584_4096
private theorem seg2048_4096 : ∀ j, 2048≤j → j<4096 → phaseCheck j=true :=
  joinRuns (i:=2048) (a:=1024) (b:=1024) seg2048_3072 seg3072_4096
theorem phaseStripe2048 : ∀ j, 2048≤j → j<4096 → phaseCheck j=true := seg2048_4096
end SplineGap.Dual.Witness
